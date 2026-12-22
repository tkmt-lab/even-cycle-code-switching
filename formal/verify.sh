#!/usr/bin/env bash
# Run from any working directory with the Lean 4.35.0 binary on PATH.
set -euo pipefail
cd "$(dirname "$0")"

version=$(lean --version)
echo "$version"
case "$version" in
  "Lean (version 4.35.0,"*) ;;
  *) echo "Lean 4.35.0 required" >&2; exit 1 ;;
esac

build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir"
# Modules on one line import only modules on earlier lines.
levels=(
  "Gate Geometry FirstRemoval CyclicLabels"
  "Counting Local Attack ThreeHoleLift Basic Prefixes LargeSchedule MovesDist R096RouteGeometry"
  "ThreeHoleStatic Legality MoveBridge CountBridge SmallRoute MovesTimes Capacity ScheduleFacts"
  "Integrated SmallLower Moves Signatures"
  "SmallOptimum LargeRoute Lower"
  "Upper"
  "Optimum"
  "Consumer"
)
read -r -a modules <<< "${levels[*]}"

# Every source in this directory must be on the list, once.
listed=$(printf '%s.lean\n' "${modules[@]}" | LC_ALL=C sort)
present=$(printf '%s\n' *.lean | LC_ALL=C sort)
[[ "$listed" == "$present" ]] || { echo "module list differs from the directory" >&2; exit 1; }
if grep -nwE 'sorry|admit|axiom|native_decide' -- *.lean; then
  echo "unexpected proof escape" >&2
  exit 1
fi

check() {
  if ! lean -j1 -o "$LEAN_PATH/$1.olean" "$1.lean" > "$LEAN_PATH/$1.log" 2>&1; then
    { echo "FAIL $1.lean"; cat "$LEAN_PATH/$1.log"; } >&2
    return 1
  fi
  echo "checked $1.lean"
}
export -f check
for level in "${levels[@]}"; do
  # At most LEAN_JOBS checks at once, 4 by default. xargs fails if any check fails.
  tr ' ' '\n' <<< "$level" | xargs -P "${LEAN_JOBS:-4}" -I{} bash -c 'check "$1"' _ {}
done

# The main theorem may use only the three standard axioms.
want="'R096.cycleOptimum' depends on axioms: [propext, Classical.choice, Quot.sound]"
grep -Fx -- "$want" "$build_dir/Consumer.log"
grep -F -- "cycleOptimum : " "$build_dir/Consumer.log"
echo "PASS ${#modules[@]} modules"
