#!/usr/bin/env bash
# One-command clean-room reproducibility script for:
#   "A General Asymptotic Diameter Theorem for Parallelizable Twisty Puzzles"
# Fails with non-zero exit code if any build, Lean axiom check, or Python assertion fails.

set -euo pipefail

ROOT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

echo "======================================================================"
echo "Clean-Room Verification Transcript"
echo "Root: $(basename "$ROOT_DIR")"
echo "OS:   $(uname -srm)"
echo "Lean: $(lean --version)"
echo "Py:   $(python3 --version)"
echo "======================================================================"

echo ""
echo "--- [Step 1] Lean 4 clean build, executable run, and #print axioms audit ---"
(
  cd "$ROOT_DIR/lean_proof"
  lake clean
  lake build
  lake exe generalpuzzle
  lake env lean Main.lean
) 2>&1 | tee "$ROOT_DIR/lean_audit.log"

# Verify zero sorryAx and zero Lean.ofReduceBool (native_decide) in axiom output
if grep -qE 'sorryAx|ofReduceBool' "$ROOT_DIR/lean_audit.log"; then
  echo "ERROR: Forbidden axiom (sorryAx or ofReduceBool) detected in lean_audit.log!" >&2
  exit 1
fi

AXIOM_LINES="$(grep -c "^'GeneralPuzzle\..*depends on axioms:" "$ROOT_DIR/lean_audit.log" || true)"
if [ "$AXIOM_LINES" -ne 31 ]; then
  echo "ERROR: Expected 31 '#print axioms' outputs, got $AXIOM_LINES!" >&2
  exit 1
fi
python3 - "$ROOT_DIR/lean_audit.log" "$ROOT_DIR/lean_mapping.json" <<'PY'
import json, re, sys
log_text = open(sys.argv[1]).read()
mapping = json.load(open(sys.argv[2]))
found = []
for line in log_text.splitlines():
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
    if m:
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found.append((m.group(1), axs))
assert len(found) == 31 == len(mapping["declarations"]), f"count mismatch: {len(found)} vs {len(mapping['declarations'])}"
for (name, axs), entry in zip(found, mapping["declarations"]):
    assert name == entry["name"], f"name mismatch: {name} != {entry['name']}"
    assert axs == entry["axioms"], f"axioms mismatch for {name}: {axs} != {entry['axioms']}"
print("lean_mapping.json cross-check PASSED: 31/31 declaration names and exact axiom lists match lean_audit.log.")
PY
echo "Lean 4 audit verified: $AXIOM_LINES headline declarations, zero sorryAx, zero ofReduceBool (exit 0)."

echo ""
echo "--- [Step 2] Standard-library Python 3.12 finite sanity checks ---"
python3 "$ROOT_DIR/verify_general_theorem.py" 2>&1 | tee "$ROOT_DIR/audit_output.txt"

if ! grep -q "ALL CHECKS PASSED" "$ROOT_DIR/audit_output.txt"; then
  echo "ERROR: Python sanity checks did not report ALL CHECKS PASSED!" >&2
  exit 1
fi

echo ""
echo "--- [Step 3] SHA-256 verification of source files ---"
if [ -f "$ROOT_DIR/CHECKSUMS.sha256" ]; then
  (cd "$ROOT_DIR" && sha256sum -c CHECKSUMS.sha256)
else
  echo "(CHECKSUMS.sha256 not yet generated; skipping checksum check.)"
fi

echo ""
echo "======================================================================"
echo "ALL CLEAN-ROOM CHECKS PASSED (exit 0)"
echo "======================================================================"
