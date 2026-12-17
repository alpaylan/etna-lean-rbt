import EtnaLean.RBT.Claims.miscolor_insert.Claims
/-!
# Axioms of the RBT/miscolor_insert claims

Each must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/RBT/Claims/miscolor_insert/Axioms.lean` (not part of the build).
-/

#print axioms RBT.Claims.miscolor_insert.bug_soundness
#print axioms RBT.Claims.miscolor_insert.fix_correctness
#print axioms RBT.Claims.miscolor_insert.fix_soundness
#print axioms RBT.Claims.miscolor_insert.fix_changes_output
