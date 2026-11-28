#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")/paper"
export PATH=~/.elan/bin:$PATH
fail=0
for pat in sorry admit axiom native_decide unsafe; do
  hits=$(grep -rn --include=*.lean "\b$pat\b" src audit.lean 2>/dev/null | wc -l | tr -d " ")
  printf "%-16s %s\n" "$pat" "$hits"
  if [ "$hits" != "0" ]; then fail=1; fi
done
if [ $fail -ne 0 ]; then echo "AUDIT FAILED"; exit 1; fi
echo '--- axiom dependencies ---'
lake env lean audit.lean
