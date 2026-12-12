#!/bin/sh
# Network conditions for the link-vs-ssh tests on a tailnet host (run there, as a
# sudoer): netem on tailscale0's egress and (through ifb0) its ingress, for the
# test ports only: tcp 2222 (the ssh arm's private sshd) and udp 7767 (the link
# daemon). Everything else on the interface is untouched.
#   cove_link_tailnet_shape.sh set "delay 150ms loss 2%" [RATE]   (RATE e.g. 256kbit)
#   cove_link_tailnet_shape.sh clear
set -u
I=tailscale0
clear() {
  sudo -n tc qdisc del dev $I root 2>/dev/null
  sudo -n tc qdisc del dev $I ingress 2>/dev/null
  sudo -n tc qdisc del dev ifb0 root 2>/dev/null
  true
}
case "$1" in
set)
  clear
  args=$2; rate=${3:-}
  [ -n "$rate" ] && args="$args rate $rate"
  sudo -n modprobe ifb numifbs=1; sudo -n ip link set ifb0 up
  sudo -n tc qdisc add dev $I root handle 1: prio bands 4 priomap 1 2 2 2 1 2 0 0 1 1 1 1 1 1 1 1
  sudo -n tc qdisc add dev $I parent 1:4 handle 40: netem $args limit 100
  for m in "17 sport 7767" "6 sport 2222"; do set -- $m
    sudo -n tc filter add dev $I parent 1: protocol ip prio 1 u32 match ip protocol $1 0xff match ip $2 $3 0xffff flowid 1:4
  done
  sudo -n tc qdisc add dev $I handle ffff: ingress
  for m in "17 dport 7767" "6 dport 2222"; do set -- $m
    sudo -n tc filter add dev $I parent ffff: protocol ip prio 1 u32 match ip protocol $1 0xff match ip $2 $3 0xffff \
      action mirred egress redirect dev ifb0
  done
  sudo -n tc qdisc add dev ifb0 root netem $args limit 100
  ;;
clear) clear ;;
show) sudo -n tc -s qdisc show dev $I; sudo -n tc -s qdisc show dev ifb0 ;;
esac
