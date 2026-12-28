#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
mkdir -p oleans
export LEAN_PATH="$ROOT/oleans${LEAN_PATH:+:$LEAN_PATH}"
: > build-clean.log
count=0
while IFS= read -r module; do
  module_path="${module//./\/}"
  printf '=== %s ===\n' "$module" | tee -a build-clean.log
  mkdir -p "$(dirname "oleans/$module_path.olean")"
  if ! lean -j 1 -o "oleans/$module_path.olean" "src/$module_path.lean" >> build-clean.log 2>&1; then
    tail -160 build-clean.log
    exit 1
  fi
  count=$((count + 1))
done < all_modules.txt
printf 'Clean-compiled %d modules.\n' "$count" | tee -a build-clean.log
lean AuditNext.lean > audit-clean.log 2>&1
python3 check_audit.py AuditNext.lean audit-clean.log | tee audit-clean-check.log
{
  rg --files src -g '*.lean' | sort | xargs sha256sum
  sha256sum AuditNext.lean build_order.py build-clean.sh check_audit.py SOURCE_ORIGINS.json THIRD_PARTY_LICENSE.txt REALROOTED-LICENSE.txt VENDOR_PROVENANCE.md
} > SOURCES.sha256
sha256sum -c SOURCES.sha256 > hash-clean-check.log
printf 'Clean build, audit, and source hashes passed.\n'
