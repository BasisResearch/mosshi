#!/bin/sh
# Two "hosts" on one Linux machine, for the link's two-host tests and the
# storm test: network namespaces covehost (10.77.0.1) and coveclient
# (10.77.0.2), joined by a veth pair, with netem on both ends. Needs sudo.
# Nothing is exposed outside the machine.
#   cove_link_netns.sh up [DELAY_MS] [LOSS%]   create (or reshape) them
#   cove_link_netns.sh shape DELAY_MS LOSS%     change delay and loss (each way)
#   cove_link_netns.sh drop | restore           take the link down / up
#   cove_link_netns.sh down                     remove them
set -eu
H=covehost C=coveclient
shape() {
  for pair in "$H vh" "$C vc"; do
    set -- $pair
    sudo ip netns exec "$1" tc qdisc replace dev "$2" root netem delay "${D}ms" loss "${L}%"
  done
}
case "${1:-}" in
up)
  D=${2:-10} L=${3:-0}
  ip netns list | grep -q "^$H" || sudo ip netns add $H
  ip netns list | grep -q "^$C" || sudo ip netns add $C
  if ! sudo ip netns exec $H ip link show vh >/dev/null 2>&1; then
    sudo ip link add vh type veth peer name vc
    sudo ip link set vh netns $H
    sudo ip link set vc netns $C
    sudo ip netns exec $H ip addr add 10.77.0.1/24 dev vh
    sudo ip netns exec $C ip addr add 10.77.0.2/24 dev vc
  fi
  for ns in $H $C; do sudo ip netns exec $ns ip link set lo up; done
  sudo ip netns exec $H ip link set vh up
  sudo ip netns exec $C ip link set vc up
  shape
  sudo ip netns exec $C ping -c1 -W2 10.77.0.1 >/dev/null && echo "netns up: 10.77.0.2 -> 10.77.0.1, ${D} ms each way, ${L}% loss"
  ;;
shape) D=$2 L=$3; shape; echo "netns: ${D} ms each way, ${L}% loss" ;;
drop) sudo ip netns exec $C ip link set vc down; echo "netns: link down" ;;
restore) sudo ip netns exec $C ip link set vc up; echo "netns: link up" ;;
down)
  sudo ip netns del $H 2>/dev/null || true
  sudo ip netns del $C 2>/dev/null || true
  echo "netns: removed" ;;
*) echo "usage: $0 up [DELAY_MS] [LOSS%] | shape DELAY_MS LOSS% | drop | restore | down"; exit 2 ;;
esac
