package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"
)

// local-send types text and then Enter into a running session, and leaves the
// pty's size and the other clients alone.
func TestLocalSendTypesTextThenEnter(t *testing.T) {
	home, err := os.MkdirTemp("/tmp", "crl")
	if err != nil {
		t.Fatal(err)
	}
	env := append(os.Environ(), "HOME="+home, "SHELL=/bin/sh", "COVE_REMOTE_NO_CAFFEINATE=1", "ENV=", "PS1=$ ")
	dir := filepath.Join(home, ".cache", "cove-remote", "ap-2")
	t.Cleanup(func() {
		if b, err := os.ReadFile(filepath.Join(dir, "info.json")); err == nil {
			var info struct{ Pid, Daemon int }
			json.Unmarshal(b, &info)
			syscall.Kill(-info.Pid, syscall.SIGHUP)
			syscall.Kill(info.Daemon, syscall.SIGTERM)
		}
		time.Sleep(100 * time.Millisecond)
		os.RemoveAll(home)
	})
	run := func(args ...string) (string, error) {
		cmd := exec.Command(testBin, args...)
		cmd.Env = env
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	// Raw mode with no echo: the program sees exactly the bytes sent, so a
	// separate "\r" after the text shows up as its own read.
	prog := `stty raw -echo; while :; do c=$(dd bs=64 count=1 2>/dev/null | od -An -c | tr -s ' '); echo "got[$c]"; done`
	if out, err := run("start", "--session", "ap-2", "--cwd", home, "--", "sh", "-c", prog); err != nil {
		t.Fatalf("start: %v\n%s", err, out)
	}
	mac := newClientFor(t, dir, "ap-2", "mac", false, 90, 25)
	time.Sleep(300 * time.Millisecond) // stty has run
	out, err := run("local-send", "--pause", "300ms", "ap-2", "carry on")
	if err != nil {
		t.Fatalf("local-send: %v\n%s", err, out)
	}
	waitFor(t, "the text and then Enter, as two reads", func() bool {
		s := mac.text()
		i := strings.Index(s, "got[ c a r r y o n")
		// `od` writes the Enter as the two characters `\` and `r`. Whether the
		// shell's own `echo` then turns them into a real carriage return is the
		// shell's business, not the link's: macOS's /bin/sh (bash with
		// `xpg_echo`) and dash do, bash 5 as /bin/sh on Linux does not. Either
		// reading says the same thing -- the Enter arrived as its own read.
		return i >= 0 && (strings.Contains(s[i:], "got[ \r") || strings.Contains(s[i:], `got[ \r`))
	})
	if cols, rows, n := status(t, dir); cols != 90 || rows != 25 || n != 1 {
		t.Errorf("after local-send: size %dx%d, %d clients; want 90x25 and the Mac alone", cols, rows, n)
	}
	if out, err := run("local-send", "no-such", "x"); err == nil || !strings.Contains(out, "no session") {
		t.Errorf("sending to a missing session: %v %s", err, out)
	}
	if out, err := run("local-send", "../etc", "x"); err == nil || !strings.Contains(out, "bad session") {
		t.Errorf("a bad session name: %v %s", err, out)
	}
}

// With cove-link (the Cove link's L2 adapter) on PATH, local-send is a typed
// send: the session's UserPromptSubmit hook commits it and local-send prints
// `submitted ID`; a retry is never typed twice; a message nothing takes is
// failed, for good. COVE_LINK_BIN names the binary; without it, skip.
func TestLocalSendTyped(t *testing.T) {
	link := os.Getenv("COVE_LINK_BIN")
	if link == "" {
		t.Skip("COVE_LINK_BIN not set")
	}
	home, err := os.MkdirTemp("/tmp", "crl")
	if err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(home, "bin")
	os.MkdirAll(bin, 0o755)
	if err := os.Symlink(link, filepath.Join(bin, "cove-link")); err != nil {
		t.Fatal(err)
	}
	env := append(os.Environ(), "HOME="+home, "SHELL=/bin/sh", "COVE_REMOTE_NO_CAFFEINATE=1", "ENV=", "PS1=$ ",
		"PATH="+bin+":"+os.Getenv("PATH"))
	t.Cleanup(func() {
		for _, s := range []string{"ap-3", "ap-4"} {
			if b, err := os.ReadFile(filepath.Join(home, ".cache", "cove-remote", s, "info.json")); err == nil {
				var info struct{ Pid, Daemon int }
				json.Unmarshal(b, &info)
				syscall.Kill(-info.Pid, syscall.SIGHUP)
				syscall.Kill(info.Daemon, syscall.SIGTERM)
			}
		}
		time.Sleep(100 * time.Millisecond)
		os.RemoveAll(home)
	})
	run := func(args ...string) (string, error) {
		cmd := exec.Command(testBin, args...)
		cmd.Env = env
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	// A fake harness: SessionStart, then each line is a prompt that goes
	// through the UserPromptSubmit hook, as Claude Code's does.
	harness := `printf '{}' | cove-link hook SessionStart
while IFS= read -r l; do
  v=$(printf '{"prompt":"%s"}' "$l" | cove-link hook UserPromptSubmit)
  case "$v" in *block*) echo "blocked[$l]";; *) echo "took[$l]";; esac
done`
	if out, err := run("start", "--session", "ap-3", "--cwd", home, "--", "sh", "-c", harness); err != nil {
		t.Fatalf("start: %v\n%s", err, out)
	}
	dir := filepath.Join(home, ".cache", "cove-remote", "ap-3")
	mac := newClientFor(t, dir, "ap-3", "mac", false, 90, 25)
	waitFor(t, "the probe", func() bool {
		_, err := os.Stat(filepath.Join(dir, "cove", "link", "probe", "ap-3.json"))
		return err == nil
	})
	out, err := run("local-send", "--pause", "200ms", "ap-3", "carry on")
	if err != nil || strings.TrimSpace(lastLine(out)) != "submitted 1" {
		t.Fatalf("typed send: %v %q", err, out)
	}
	out, err = run("local-send", "--pause", "200ms", "--id", "1", "ap-3", "carry on")
	if err != nil || strings.TrimSpace(lastLine(out)) != "submitted 1" {
		t.Fatalf("retried send: %v %q", err, out)
	}
	time.Sleep(300 * time.Millisecond)
	if n := strings.Count(mac.text(), "took[carry on]"); n != 1 {
		t.Errorf("the prompt was taken %d times; want once", n)
	}

	// A session whose harness never takes input: the send fails, for good.
	idle := `printf '{}' | cove-link hook SessionStart; sleep 100`
	if out, err := run("start", "--session", "ap-4", "--cwd", home, "--", "sh", "-c", idle); err != nil {
		t.Fatalf("start: %v\n%s", err, out)
	}
	dir4 := filepath.Join(home, ".cache", "cove-remote", "ap-4")
	waitFor(t, "the probe", func() bool {
		_, err := os.Stat(filepath.Join(dir4, "cove", "link", "probe", "ap-4.json"))
		return err == nil
	})
	out, err = run("local-send", "--pause", "100ms", "--wait", "1s", "ap-4", "hello")
	if err == nil || strings.TrimSpace(lastLine(out)) != "failed 1" {
		t.Fatalf("untaken send: %v %q", err, out)
	}
}

func lastLine(s string) string {
	l := strings.Split(strings.TrimRight(s, "\n"), "\n")
	return l[len(l)-1]
}
