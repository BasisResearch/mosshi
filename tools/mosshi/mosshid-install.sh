#!/bin/sh
# Install mosshid (the Cove link's host daemon) for this user, without touching
# the system's configuration: binaries in ~/.local/share/mosshi/bin, the
# allowlist in ~/.config/mosshi/allow, a per-user service (launchd agent on
# macOS, systemd --user unit on Linux) bound to this host's tailnet address.
# Usage: mosshid-install.sh MOSSHI_BINARY ALLOW_FILE TAILNET_IP [PORT]
set -e
BIN=$1; ALLOW=$2; IP=$3; PORT=${4:-7767}
D=$HOME/.local/share/mosshi; B=$D/bin
mkdir -p "$B" "$D/holders" "$HOME/.config/mosshi"
cp "$BIN" "$B/mosshi.new" && chmod 755 "$B/mosshi.new" && mv "$B/mosshi.new" "$B/mosshi"
rm -f "$B/cove-link"   # an install from before the rename (its wrappers are replaced below)
printf '#!/bin/sh\n# mosshid: the mosshi host daemon (mosshi daemon ...)\nexec "$(dirname "$0")/mosshi" daemon "$@"\n' > "$B/mosshid"
chmod 755 "$B/mosshid"
# the daemon reads ~/.config/mosshi/allow, else the pre-rename ~/.config/cove-link/allow:
# a host that has either keeps it; otherwise the given file goes in the new place
[ -f "$HOME/.config/mosshi/allow" ] || [ -f "$HOME/.config/cove-link/allow" ] || cp "$ALLOW" "$HOME/.config/mosshi/allow"
# NixOS runs no generic dynamically linked binary: point this one at a Nix
# glibc, kept from garbage collection by its out-link here (no system change).
if [ -e /etc/NIXOS ]; then
  nix build nixpkgs#glibc.out --out-link "$D/glibc"
  nix shell nixpkgs#patchelf -c patchelf --set-interpreter "$D/glibc/lib/ld-linux-x86-64.so.2" --set-rpath "$D/glibc/lib" "$B/mosshi"
fi
SH=${SHELL:-/bin/sh}
case "$(uname)" in
Darwin)
  P=$HOME/Library/LaunchAgents/com.kirancodes.mosshid.plist
  mkdir -p "$HOME/Library/LaunchAgents"
  cat > "$P" <<PL
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>Label</key><string>com.kirancodes.mosshid</string>
  <key>ProgramArguments</key><array><string>$B/mosshid</string><string>--bind</string><string>$IP</string><string>--port</string><string>$PORT</string></array>
  <key>EnvironmentVariables</key><dict>
    <key>COVE_LINK_DIR</key><string>$D/holders</string>
    <key>SHELL</key><string>$SH</string>
    <key>PATH</key><string>/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin:/usr/sbin:/sbin</string>
  </dict>
  <key>RunAtLoad</key><true/>
  <key>KeepAlive</key><true/>
  <key>AbandonProcessGroup</key><true/>
  <key>StandardOutPath</key><string>$D/mosshid.log</string>
  <key>StandardErrorPath</key><string>$D/mosshid.log</string>
</dict></plist>
PL
  launchctl bootout "gui/$(id -u)/com.kirancodes.mosshid" 2>/dev/null || true
  launchctl bootstrap "gui/$(id -u)" "$P"
  ;;
Linux)
  U=$HOME/.config/systemd/user/mosshid.service
  mkdir -p "$(dirname "$U")"
  cat > "$U" <<UN
[Unit]
Description=mosshid, the Cove link host daemon (tailnet $IP:$PORT; allowlist ~/.config/mosshi/allow, else ~/.config/cove-link/allow)

[Service]
ExecStart=$B/mosshid --bind $IP --port $PORT
Environment=COVE_LINK_DIR=$D/holders SHELL=$SH PATH=/run/current-system/sw/bin:/usr/local/bin:/usr/bin:/bin
KillMode=process
Restart=always
RestartSec=2
StandardOutput=append:$D/mosshid.log
StandardError=append:$D/mosshid.log

[Install]
WantedBy=default.target
UN
  systemctl --user daemon-reload
  systemctl --user enable --now mosshid.service
  ;;
esac
echo "mosshid installed: $B (log $D/mosshid.log)"
