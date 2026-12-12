package main

// `cove-remote local-send SESSION TEXT`: type TEXT and then Enter into a
// session on this host, as if someone had typed it in its terminal. The agent
// census (cove/census/agent-census.py) uses it to wake an agent that stopped on
// a usage limit. It connects to the daemon's socket as a viewer (so it never
// takes the pty's size or the board's place), sends TEXT, waits for the ack,
// pauses so a TUI (Claude Code) takes the text as typed rather than as a paste
// ending in Enter, then sends a lone "\r".
//
// With `cove-link` on PATH (the Cove link's L2 adapter, in Mochi) the send is
// typed: `cove-link send` records it as injected first, the session's
// UserPromptSubmit hook commits it, and local-send waits for that and prints
// `submitted ID`. If nothing commits it within --wait it is marked failed
// (`cove-link fail`), and the hook will block it if it is submitted later, so
// a message reported failed is never acted on: it prints `failed ID` and exits 1.
// When the session's probe says the typed path is off (old hooks, a harness
// version without the fields it needs) it falls back to plain typing and prints
// `typed`: the text went into the terminal, unconfirmed. For a Codex session
// started by cove-codex.sh (or opencode by cove-opencode.sh), cove-link starts
// the turn through Codex's app-server (opencode's server) itself and answers
// `submitted`/`failed` directly: nothing is typed.

import (
	"bufio"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"time"
)

func runLocalSend(args []string) error {
	fs := flag.NewFlagSet("local-send", flag.ExitOnError)
	pause := fs.Duration("pause", 600*time.Millisecond, "wait between the text and Enter")
	noEnter := fs.Bool("no-enter", false, "type the text only")
	msgID := fs.Int("id", 0, "message id for a typed send (a retry with the same id is not typed twice)")
	wait := fs.Duration("wait", 30*time.Second, "how long a typed send waits for the harness to take it")
	plain := fs.Bool("plain", false, "never use cove-link: plain typing")
	fs.Usage = func() {
		fmt.Fprintln(os.Stderr, "usage: cove-remote local-send [--pause 600ms] [--no-enter] SESSION TEXT")
		fs.PrintDefaults()
	}
	fs.Parse(args)
	if fs.NArg() != 2 {
		fs.Usage()
		os.Exit(2)
	}
	sess, text := fs.Arg(0), fs.Arg(1)
	if !sessionRe.MatchString(sess) {
		return fmt.Errorf("bad session name %q", sess)
	}
	if _, err := os.Stat(filepath.Join(sessionDir(sess), "info.json")); err != nil {
		return fmt.Errorf("no session %s", sess)
	}
	if _, proto, _ := sessionDaemon(sess); proto < 3 {
		// An old daemon serves one client at a time: connecting would kick the Mac off.
		return fmt.Errorf("session %s has an old daemon; `cove-remote local-upgrade --shim %s` fronts it", sess, sess)
	}
	enter := ""
	if !*noEnter {
		enter = "\r"
	}
	link, err := exec.LookPath("cove-link")
	if *plain || *noEnter || err != nil {
		return sendInput(sess, text, enter, *pause)
	}
	return typedSend(link, sess, text, *msgID, *pause, *wait)
}

// coveLink runs cove-link against sess's Cove dir (the one its hooks write).
func coveLink(link, sess string, args ...string) (string, error) {
	cmd := exec.Command(link, args...)
	cmd.Env = append(os.Environ(), "KITTY_COVE_DIR="+filepath.Join(sessionDir(sess), "cove"))
	out, err := cmd.Output()
	return strings.TrimSpace(string(out)), err
}

func typedSend(link, sess, text string, id int, pause, wait time.Duration) error {
	args := []string{"send", sess, text}
	if id > 0 {
		args = append(args, "--id", strconv.Itoa(id))
	}
	out, err := coveLink(link, sess, args...)
	f := strings.Fields(out)
	if err != nil || len(f) < 2 {
		// The adapter itself is broken: say so, and fall back rather than fail.
		fmt.Fprintf(os.Stderr, "cove-remote: cove-link send failed (%v); typing plainly\n", err)
		if err := sendInput(sess, text, "\r", pause); err != nil {
			return err
		}
		fmt.Println("typed")
		return nil
	}
	mid := f[0]
	switch f[1] {
	case "submitted":
		// Codex (cove-link's app-server path): already started, acknowledged by
		// the turn/start reply; nothing is typed.
		fmt.Println("submitted", mid)
		return nil
	case "failed":
		fmt.Println("failed", mid)
		os.Exit(1)
	case "unknown":
		// Not settled yet (a lost reply and no history): a retry with --id settles it.
		fmt.Fprintf(os.Stderr, "cove-remote: %s\n", out)
		fmt.Println("unknown", mid)
		os.Exit(1)
	case "pty":
		fmt.Fprintf(os.Stderr, "cove-remote: typed path off for %s: %s\n", sess, strings.Join(f[2:], " "))
		if err := sendInput(sess, text, "\r", pause); err != nil {
			return err
		}
		fmt.Println("typed")
		return nil
	case "new":
		if err := sendInput(sess, text, "\r", pause); err != nil {
			// Not typed: fail it now, so it can never be taken later.
			coveLink(link, sess, "fail", sess, mid)
			return err
		}
	case "known":
		// A retry: never typed twice; report where the first one got to.
	}
	deadline := time.Now().Add(wait)
	for {
		st, _ := coveLink(link, sess, "status", sess, mid)
		switch st {
		case "submitted":
			fmt.Println("submitted", mid)
			return nil
		case "failed":
			fmt.Println("failed", mid)
			os.Exit(1)
		}
		if time.Now().After(deadline) {
			// Under the table's lock: either the hook took it first, or it is failed
			// for good and the hook will block it.
			if st, _ := coveLink(link, sess, "fail", sess, mid); st == "submitted" {
				fmt.Println("submitted", mid)
				return nil
			}
			fmt.Println("failed", mid)
			os.Exit(1)
		}
		time.Sleep(200 * time.Millisecond)
	}
}

// sendInput writes text, then (after pause) enter, into sess's pty, each
// acknowledged by the daemon before it returns.
func sendInput(sess, text, enter string, pause time.Duration) error {
	c, err := net.DialTimeout("unix", filepath.Join(sessionDir(sess), "sock"), 5*time.Second)
	if err != nil {
		return fmt.Errorf("session %s isn't answering: %v", sess, err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(15*time.Second + pause))
	fw := &frameWriter{w: c}
	host, _ := os.Hostname()
	// A fresh client id each time: input offsets are per client, from 0.
	h := hello{Session: sess, Client: fmt.Sprintf("send-%s-%d-%d", host, os.Getpid(), time.Now().UnixNano()),
		Resume: -1, Replay: 1, Viewer: true}
	if err := fw.json(fHello, h); err != nil {
		return err
	}
	r := bufio.NewReaderSize(c, 64<<10)
	f, err := readFrame(r)
	if err != nil {
		return err
	}
	if f.t != fWelcome {
		return errors.New("expected welcome")
	}
	var w welcome
	if err := json.Unmarshal(f.p, &w); err != nil {
		return err
	}
	if w.Exited {
		return fmt.Errorf("session %s's program has exited", sess)
	}
	// Output and the rest arrive regardless; only acks matter here.
	acks := make(chan int64, 8)
	go func() {
		for {
			f, err := readFrame(r)
			if err != nil {
				close(acks)
				return
			}
			if f.t == fInputAck {
				ack, _ := u64(f.p)
				acks <- ack
			}
		}
	}()
	waitAck := func(want int64) error {
		for {
			select {
			case a, ok := <-acks:
				if !ok {
					return errors.New("the daemon hung up")
				}
				if a >= want {
					return nil
				}
			case <-time.After(5 * time.Second):
				return errors.New("no ack from the daemon")
			}
		}
	}
	var off int64
	if text != "" {
		if err := fw.offset(fInput, off, []byte(text)); err != nil {
			return err
		}
		off += int64(len(text))
		if err := waitAck(off); err != nil {
			return err
		}
	}
	if enter != "" {
		if text != "" {
			time.Sleep(pause)
		}
		if err := fw.offset(fInput, off, []byte(enter)); err != nil {
			return err
		}
		off += int64(len(enter))
		if err := waitAck(off); err != nil {
			return err
		}
	}
	return nil
}
