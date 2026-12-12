package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"testing"
)

func TestChooseLink(t *testing.T) {
	dir := t.TempDir()
	bin := filepath.Join(dir, "cove-link")
	os.WriteFile(bin, []byte("#!/bin/sh\n"), 0o755)
	t.Setenv("HOME", dir)
	t.Setenv("COVE_LINK_CARRIER_DIR", filepath.Join(dir, "carrier"))
	t.Setenv("COVE_LINK_BIN", bin)
	t.Setenv("COVE_LINK_ADDR", "")
	t.Setenv("COVE_LINK_PORT", "")
	t.Setenv("COVE_LINK_HOSTS", "box, air")
	up := func(string, string) bool { return true }
	down := func(string, string) bool { return false }
	want := []string{bin, "attach", "--host", "box", "--cwd", "/w", "--create", "s1", "--", "/bin/sh", "-c", "make test"}

	if a, why := chooseLink("other", "s1", "/w", "make test", false, false, false, up); a != nil {
		t.Fatalf("unlisted host took the link (%s)", why)
	}
	if a, _ := chooseLink("box", "s1", "/w", "make test", true, false, false, up); a != nil {
		t.Fatal("a viewer took the link")
	}
	if a, _ := chooseLink("box", "s1", "/w", "make test", false, true, false, up); a != nil {
		t.Fatal("a hot-upgrade resume took the link")
	}
	if a, why := chooseLink("box", "s1", "/w", "make test", false, false, false, down); a != nil || why != "mosshid did not answer" {
		t.Fatalf("unreachable daemon: %v %q", a, why)
	}
	a, _ := chooseLink("box", "s1", "/w", "make test", false, false, false, up)
	if !reflect.DeepEqual(a, want) {
		t.Fatalf("argv %q, want %q", a, want)
	}
	// An empty command: the host's login shell (no `--`).
	if a, _ := chooseLink("box", "s2", "", "", false, false, false, up); !reflect.DeepEqual(a, []string{bin, "attach", "--host", "box", "--create", "s2"}) {
		t.Fatalf("empty cmd argv %q", a)
	}
	// A session that ran over ssh stays there, even with the daemon up.
	recordCarrier("box", "s3", "ssh")
	if a, why := chooseLink("box", "s3", "/w", "", false, false, false, up); a != nil || why != "session started over ssh" {
		t.Fatalf("ssh session moved to the link: %v %q", a, why)
	}
	// A session on the link stays there without a probe.
	recordCarrier("box", "s4", "link")
	probed := false
	a, _ = chooseLink("box", "s4", "/w", "", false, false, false, func(string, string) bool { probed = true; return false })
	if a == nil || probed {
		t.Fatalf("link session: argv %v, probed %v", a, probed)
	}
	// Named with --session and not attached from here: ssh (it may run under the ssh server).
	if a, why := chooseLink("box", "s6", "/w", "", false, false, true, up); a != nil || why != "session named with --session, not started here" {
		t.Fatalf("named session took the link: %v %q", a, why)
	}
	// ... unless it is on the link already.
	recordCarrier("box", "s7", "link")
	if a, _ := chooseLink("box", "s7", "/w", "", false, false, true, up); a == nil {
		t.Fatal("a named session recorded on the link went to ssh")
	}
	// No cove-link here: ssh.
	t.Setenv("COVE_LINK_BIN", "")
	t.Setenv("PATH", dir+"/nothing")
	if a, why := chooseLink("box", "s5", "/w", "", false, false, false, up); a != nil || why != "mosshi not installed" {
		t.Fatalf("no binary: %v %q", a, why)
	}
}

func TestMaybeExecLinkRecordsSSH(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("HOME", dir)
	t.Setenv("COVE_LINK_CARRIER_DIR", dir)
	t.Setenv("COVE_LINK_BIN", filepath.Join(dir, "missing-but-set"))
	t.Setenv("COVE_LINK_HOSTS", "box")
	t.Setenv("COVE_LINK_ADDR", "")
	t.Setenv("COVE_LINK_PORT", "")
	// The probe runs the (missing) binary, fails, so this attach and session use ssh.
	maybeExecLink(func(string, ...any) {}, "box", "s1", "/w", "", false, false, false, "auto", "")
	if c := carrierOf("box", "s1"); c != "ssh" {
		t.Fatalf("carrier %q, want ssh", c)
	}
	// Unlisted hosts leave no record.
	maybeExecLink(func(string, ...any) {}, "elsewhere", "s1", "/w", "", false, false, false, "auto", "")
	if c := carrierOf("elsewhere", "s1"); c != "" {
		t.Fatalf("unlisted host recorded %q", c)
	}
}

func TestWithPredict(t *testing.T) {
	a := []string{"/bin/cove-link", "attach", "--host", "box", "--create", "s1"}
	if got := withPredict(a, "auto"); !reflect.DeepEqual(got, a) {
		t.Fatalf("auto: %v", got)
	}
	want := []string{"/bin/cove-link", "attach", "--host", "box", "--predict", "on", "--create", "s1"}
	if got := withPredict(a, "on"); !reflect.DeepEqual(got, want) {
		t.Fatalf("on: %v", got)
	}
	if !reflect.DeepEqual(a, []string{"/bin/cove-link", "attach", "--host", "box", "--create", "s1"}) {
		t.Fatalf("input changed: %v", a)
	}
}

// The switch in ~/.config/cove-remote/hosts: a host with a `link ADDR:PORT`
// line takes the link at that address; without the line, ssh; the meta file
// written before the exec says "carrier": "link".
func TestHostsFileSwitch(t *testing.T) {
	dir := t.TempDir()
	bin := filepath.Join(dir, "cove-link")
	os.WriteFile(bin, []byte("#!/bin/sh\n"), 0o755)
	t.Setenv("HOME", dir)
	t.Setenv("COVE_LINK_CARRIER_DIR", filepath.Join(dir, "carrier"))
	t.Setenv("COVE_LINK_BIN", bin)
	t.Setenv("COVE_LINK_HOSTS", "")
	t.Setenv("COVE_LINK_ADDR", "")
	t.Setenv("COVE_LINK_PORT", "")
	up := func(string, string) bool { return true }
	if a, _ := chooseLink("hetzner-mochi", "s1", "", "", false, false, false, up); a != nil {
		t.Fatal("no hosts file: took the link")
	}
	os.MkdirAll(filepath.Join(dir, ".config", "cove-remote"), 0o755)
	os.WriteFile(filepath.Join(dir, ".config", "cove-remote", "hosts"),
		[]byte("aws-dev  wake  x\nhetzner-mochi  link  100.69.121.94:7767\nvibux  mosshi  100.107.43.4\n"), 0o644)
	want := []string{bin, "attach", "--host", "hetzner-mochi", "--addr", "100.69.121.94", "--port", "7767", "--create", "s2"}
	if a, _ := chooseLink("hetzner-mochi", "s2", "", "", false, false, false, up); !reflect.DeepEqual(a, want) {
		t.Fatalf("argv %q, want %q", a, want)
	}
	// the mosshi keyword, port defaulted
	if a, _ := chooseLink("vibux", "s4", "", "", false, false, false, up); !reflect.DeepEqual(a, []string{bin, "attach", "--host", "vibux", "--addr", "100.107.43.4", "--create", "s4"}) {
		t.Fatalf("mosshi keyword argv %q", a)
	}
	if a, _ := chooseLink("aws-dev", "s3", "", "", false, false, false, up); a != nil {
		t.Fatal("a host without a link line took the link")
	}
	meta := filepath.Join(dir, "m.json")
	writeLinkMeta(meta, "hetzner-mochi", "s2", "/w", "claude --resume")
	var m map[string]any
	b, _ := os.ReadFile(meta)
	if json.Unmarshal(b, &m) != nil || m["carrier"] != "mosshi" || m["host"] != "hetzner-mochi" || m["agent"] != "claude" || m["connected"] != true {
		t.Fatalf("meta %s", b)
	}
}
