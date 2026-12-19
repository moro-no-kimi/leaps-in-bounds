#!/bin/sh
# Use only the pinned statement, checker and proof modules in a clean build.
set -eu
cd "$(dirname "$0")/.."
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
mkdir -p "$root/scripts" "$root/formal/LeapsInBounds/Statements" "$root/formal/LeapsInBounds/Proofs"
cp scripts/check_lean.lean "$root/scripts/"
cp formal/lean-toolchain formal/lakefile.toml formal/lake-manifest.json "$root/formal/"
cp formal/LeapsInBounds/Statements/BinaryCode.lean "$root/formal/LeapsInBounds/Statements/"
cp -R formal/LeapsInBounds/Proofs/A25 "$root/formal/LeapsInBounds/Proofs/"
cp a25-replay/* "$root/"
cd "$root"
command -v lake >/dev/null
export LEAN_NUM_THREADS=1
unset LEAN_PATH
mkdir -p logs
sha256sum --quiet -c SHA256SUMS
python3 -ISB control.py > logs/control-build.json
python3 -ISB verify_control.py > logs/control-verify.json
python3 -ISB test_paths.py > logs/control-paths.log
python3 -ISB control16.py > logs/control16.log
python3 -ISB controls_fan.py > logs/controls_fan.log
python3 -ISB controls_star.py > logs/controls_star.log
python3 -ISB controls_cube.py > logs/controls_cube.log
python3 -ISB controls_switch.py > logs/controls_switch.log
python3 -ISB controls_strict.py > logs/controls_strict.log
python3 -ISB controls_cone.py > logs/controls_cone.log
python3 -ISB controls_wing.py > logs/controls_wing.log
python3 -ISB controls_pulse.py > logs/controls_pulse.log
python3 -ISB controls_slice.py > logs/controls_slice.log
python3 -ISB controls_shadow.py > logs/controls_shadow.log
python3 -ISB controls_shard.py > logs/controls_shard.log
python3 -ISB controls_bank.py > logs/controls_bank.log
python3 -ISB controls_edge.py > logs/controls_edge.log
python3 -ISB controls_gate.py > logs/controls_gate.log
python3 -ISB controls_duo.py > logs/controls_duo.log
python3 -ISB controls_mirror.py > logs/controls_mirror.log
python3 -ISB controls_upper53.py > logs/controls_upper53.log
python3 -ISB wing_obstacle.py > logs/wing_obstacle.log
python3 -ISB blend_obstacle.py > logs/blend_obstacle.log
sha256sum --quiet -c SHA256SUMS
cd formal
[ ! -e .lake/build ] || { printf 'Clean extraction required.\n'; exit 1; }
lean --version
lake exe cache get Mathlib.InformationTheory.Hamming
lake env printenv LEAN_PATH > ../logs/leanpath
export LEAN_PATH=$(python3 -ISB -c 'from pathlib import Path; print(Path("../logs/leanpath").read_text().strip())')
mkdir -p .lake/build/lib/lean/LeapsInBounds/Statements .lake/build/lib/lean/LeapsInBounds/Proofs/A25
p=LeapsInBounds/Statements/BinaryCode
lean -j1 -o .lake/build/lib/lean/$p.olean $p.lean
while read -r m; do
  p=LeapsInBounds/Proofs/A25/$m
  echo "Building $m"
  lean -j1 -s 65536 -DwarningAsError=true -o .lake/build/lib/lean/$p.olean $p.lean </dev/null || exit 1
done < ../modules.txt
lean -j1 -DwarningAsError=true ../Audit.lean > ../logs/axioms.log || { tail -30 ../logs/axioms.log; exit 1; }
for t in check negative; do
  echo "Replaying $t.json"
  lean -j1 -s 65536 --run ../scripts/check_lean.lean "../$t.json" > "../logs/$t-result.json"
done
cd "$root"
cat logs/check-result.json
python3 -ISB audit.py
printf '%s\n' 'PASS: unrestricted UpperBound 25 12 53'