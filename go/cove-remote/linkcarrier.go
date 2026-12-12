package main

// The Cove link (mosshi) as attach's carrier, behind a switch. For a host with a
// `mosshi ADDR:PORT` line in ~/.config/cove-remote/hosts (or `link ADDR:PORT`;
// hosts.go; deleting the line is the off switch), or listed in COVE_LINK_HOSTS (comma-separated, with
// COVE_LINK_ADDR/COVE_LINK_PORT: tests), `cove-remote attach` hands the window to
// `cove-link attach --host` (the verified link over UDP on the tailnet; see
// docs/link-protocol.md in Mochi) instead of dialing ssh. ssh stays the
// carrier, with nothing changed, when:
//   - the host isn't listed, or the attach is a viewer or a hot-upgrade resume;
//   - cove-link isn't installed here (COVE_LINK_BIN, else beside this binary,
//     else on PATH);
//   - the session already ran over ssh from this machine: it lives in the Go
//     server's abduco, which the link can't reach;
//   - the host's link daemon doesn't answer within linkReachMs
//     (`cove-link reach`), so a host without it costs one short wait.
// The session's carrier is remembered here (linkCarrierDir), so it is
// attached the same way every time. On the link, the termling's Cove meta
// file says "carrier": "mosshi" (the nameplate shows it).

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
)

const linkReachMs = 3000

// linkSetting: the host's `mosshi ADDR[:PORT]` line (mosshi is the link's
// user-facing name; `link`, its first keyword, is still read).
func linkSetting(host string) string {
	if v := hostSetting(host, "mosshi"); v != "" {
		return v
	}
	return hostSetting(host, "link")
}

// linkListed: whether host's attaches try the link.
func linkListed(host string) bool {
	if linkSetting(host) != "" {
		return true
	}
	for _, h := range linkHosts() {
		if h == host {
			return true
		}
	}
	return false
}

// linkAddr: the host's link daemon address and port ("" for cove-link's
// defaults): COVE_LINK_ADDR/COVE_LINK_PORT, else its `link ADDR[:PORT]` setting.
func linkAddr(host string) (addr, port string) {
	addr, port = os.Getenv("COVE_LINK_ADDR"), os.Getenv("COVE_LINK_PORT")
	if addr != "" || port != "" {
		return addr, port
	}
	v := strings.TrimSpace(linkSetting(host))
	if i := strings.LastIndex(v, ":"); i >= 0 {
		return v[:i], v[i+1:]
	}
	return v, ""
}

func linkHosts() []string {
	var hs []string
	for _, h := range strings.Split(os.Getenv("COVE_LINK_HOSTS"), ",") {
		if h = strings.TrimSpace(h); h != "" {
			hs = append(hs, h)
		}
	}
	return hs
}

func linkCarrierDir() string {
	if d := os.Getenv("COVE_LINK_CARRIER_DIR"); d != "" {
		return d
	}
	home, _ := os.UserHomeDir()
	return filepath.Join(home, ".cache", "cove-remote", "carrier")
}

func carrierPath(host, sess string) string {
	return filepath.Join(linkCarrierDir(), host, sess)
}

// carrierOf: "link", "ssh", or "" for a session not attached from here before.
func carrierOf(host, sess string) string {
	b, err := os.ReadFile(carrierPath(host, sess))
	if err != nil {
		return ""
	}
	return strings.TrimSpace(string(b))
}

func recordCarrier(host, sess, carrier string) {
	p := carrierPath(host, sess)
	if os.MkdirAll(filepath.Dir(p), 0o700) == nil {
		os.WriteFile(p, []byte(carrier+"\n"), 0o600)
	}
}

func coveLinkBin() string {
	if b := os.Getenv("COVE_LINK_BIN"); b != "" {
		return b
	}
	// mosshi (the link's name since 2026-12-12; cove-link before it), beside
	// this binary (cove/bin) first: off PATH, so local-send's typed path
	// (send.go, cove-link on PATH) is not switched on with it
	names := []string{"mosshi", "cove-link"}
	if self, err := os.Executable(); err == nil {
		for _, n := range names {
			if b := filepath.Join(filepath.Dir(self), n); fileExecutable(b) {
				return b
			}
		}
	}
	for _, n := range names {
		if b, err := exec.LookPath(n); err == nil {
			return b
		}
	}
	return ""
}

func fileExecutable(p string) bool {
	st, err := os.Stat(p)
	return err == nil && !st.IsDir() && st.Mode()&0o111 != 0
}

// linkAttachArgs: the cove-link command line for this attach. cmd is a shell
// line (as for ssh); empty means the host's login shell.
func linkAttachArgs(bin, host, sess, dir, cmd string) []string {
	args := []string{bin, "attach", "--host", host}
	a, p := linkAddr(host)
	if a != "" {
		args = append(args, "--addr", a)
	}
	if p != "" {
		args = append(args, "--port", p)
	}
	if dir != "" {
		args = append(args, "--cwd", dir)
	}
	args = append(args, "--create", sess)
	if cmd != "" {
		args = append(args, "--", "/bin/sh", "-c", cmd)
	}
	return args
}

// chooseLink decides the carrier. It returns the cove-link argv when the link
// should carry this attach, else nil (and why, for the log).
func chooseLink(host, sess, dir, cmd string, viewer, resume, named bool, reach func(bin, host string) bool) ([]string, string) {
	switch {
	case !linkListed(host):
		return nil, "host not in COVE_LINK_HOSTS"
	case viewer:
		return nil, "viewer"
	case resume:
		return nil, "hot-upgrade resume"
	}
	bin := coveLinkBin()
	if bin == "" {
		return nil, "mosshi not installed"
	}
	switch carrierOf(host, sess) {
	case "ssh":
		return nil, "session started over ssh"
	case "link":
		// It lives in the link's holder: no probe (attach waits for the link).
		return linkAttachArgs(bin, host, sess, dir, cmd), "session on the link"
	}
	if named {
		// Not attached from here before, named with --session: it may already run
		// under the host's ssh-side server (cove-remote start, a handoff), which
		// the link can't reach; creating it on the link would start an empty one.
		return nil, "session named with --session, not started here"
	}
	if !reach(bin, host) {
		return nil, "mosshid did not answer"
	}
	return linkAttachArgs(bin, host, sess, dir, cmd), "mosshid answered"
}

func reachLink(bin, host string) bool {
	args := []string{"reach", "--host", host, "--ms", strconv.Itoa(linkReachMs)}
	a, p := linkAddr(host)
	if a != "" {
		args = append(args, "--addr", a)
	}
	if p != "" {
		args = append(args, "--port", p)
	}
	return exec.Command(bin, args...).Run() == nil
}

// maybeExecLink replaces this process with cove-link when the link is the
// carrier; otherwise it records ssh (for a listed host) and returns.
// predict is cove-remote's --predict, passed on: cove-link attach draws the
// same local echo prediction (cove-link's CoveLink/Predict.lean).
func maybeExecLink(logf func(string, ...any), host, sess, dir, cmd string, viewer, resume, named bool, predict, metaPath string) {
	if !linkListed(host) {
		return
	}
	argv, why := chooseLink(host, sess, dir, cmd, viewer, resume, named, reachLink)
	if argv == nil {
		logf("carrier: ssh (%s)", why)
		listed := why != "host not in COVE_LINK_HOSTS" // nor with a link setting
		if listed && !viewer && carrierOf(host, sess) == "" {
			recordCarrier(host, sess, "ssh")
		}
		return
	}
	argv = withPredict(argv, predict)
	logf("carrier: mosshi (%s): %s", why, strings.Join(argv, " "))
	recordCarrier(host, sess, "link")
	writeLinkMeta(metaPath, host, sess, dir, cmd)
	err := syscall.Exec(argv[0], argv, os.Environ())
	// Exec failed: this attach goes over ssh after all, and so does the session.
	logf("carrier: exec %s: %v; ssh instead", argv[0], err)
	recordCarrier(host, sess, "ssh")
	fmt.Fprintf(os.Stderr, "cove-remote: mosshi: %v; using ssh\r\n", err)
}

// writeLinkMeta tells the local Cove this termling runs on host over the link
// (cove-link attach keeps it up across network changes itself; what runs there
// is guessed from the command, as the ssh path's mux reports it).
func writeLinkMeta(metaPath, host, sess, dir, cmd string) {
	if metaPath == "" {
		return
	}
	agent := "shell"
	for _, a := range []string{"opencode", "codex", "claude"} {
		if strings.Contains(cmd, a) {
			agent = a
			break
		}
	}
	m := map[string]any{"host": host, "session": sess, "connected": true, "carrier": "mosshi",
		"agent": agent, "busy": agent != "shell", "cwd": dir, "client_pid": os.Getpid()}
	b, _ := json.Marshal(m)
	tmp := metaPath + ".tmp"
	if os.WriteFile(tmp, b, 0o644) == nil {
		os.Rename(tmp, metaPath)
	}
}

// withPredict adds cove-remote's --predict mode to a cove-link attach argv
// (after "attach --host HOST"); auto is cove-link's default too.
func withPredict(argv []string, predict string) []string {
	if predict == "" || predict == "auto" || len(argv) < 4 {
		return argv
	}
	return append(argv[:4:4], append([]string{"--predict", predict}, argv[4:]...)...)
}
