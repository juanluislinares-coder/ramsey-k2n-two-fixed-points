#!/usr/bin/env bash
# Verificación independiente del manuscrito. No instala ni modifica dependencias.
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"
root=${MATHLIB_PROYECTO:-"$base"}
export LEAN_NUM_THREADS=1
export LEAN_SYSROOT="$(lean --print-prefix)"
export PATH="$LEAN_SYSROOT/bin:$PATH"
lean --version | grep 'version 4.29.1,'
expected=5e932f97dd25535344f80f9dd8da3aab83df0fe6
if [[ "$(git -C "$root/.lake/packages/mathlib" rev-parse HEAD)" != "$expected" ]]; then
  echo "Se necesita Mathlib $expected. Consulte README.md." >&2
  exit 2
fi
mkdir -p build
work=$(mktemp -d "$base/build/revision.XXXXXXXX")
echo "$work"
export LEAN_PATH="$work"
for path in "$root"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d "$path" ]] && export LEAN_PATH="$LEAN_PATH:$path"
done
cp ./*.lean modulos.txt "$work"/
cd "$work"
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom)([^[:alnum:]_]|$)' *.lean; then
  echo "Revisar las declaraciones señaladas antes de compilar." >&2
  exit 3
fi
check_lean_module() {
  local m="$1"
  [[ "$m" =~ ^[A-Za-z0-9_]+$ ]] || exit 4
  [[ -f "$m.lean" && ! -f "$m.olean" ]] || exit 5
  nice -n 10 lean -j1 -M4800 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 6; }
  if grep -E 'sorryAx|error:|Lean.ofReduceBool|Lean.trustCompiler' "$m.log"; then exit 7; fi
  if grep 'depends on axioms' "$m.log" | grep -vE '\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$'; then exit 8; fi
  grep -F 'warning:' "$m.log" || true
  nice -n 10 leanchecker -v "$m" > "$m.check" 2>&1 || { cat "$m.check"; exit 9; }
  grep -Fxq "replaying $m" "$m.check"
  echo "$m OK"
}
while IFS= read -r module; do
  check_lean_module "$module"
done < modulos.txt
test "$(wc -l < modulos.txt)" -eq 8
test "$(grep -c 'depends on axioms' Indice.log)" -eq 17
cat Indice.log
echo "8/8 Lean + leanchecker, 17/17 axiom checks."
