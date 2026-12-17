import EtnaLean.RBT.Claims.swap_cd.Claims
/-!
# Axioms of the RBT/swap_cd claims

Each must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/RBT/Claims/swap_cd/Axioms.lean` (not part of the build).
-/

#print axioms RBT.Claims.swap_cd.bug_soundness
#print axioms RBT.Claims.swap_cd.fix_correctness
#print axioms RBT.Claims.swap_cd.fix_soundness
#print axioms RBT.Claims.swap_cd.fix_changes_output
