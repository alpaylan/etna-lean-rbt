import EtnaLean.RBT.Claims.swap_bc.Claims
/-!
# Axioms of the RBT/swap_bc claims

Each must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/RBT/Claims/swap_bc/Axioms.lean` (not part of the build).
-/

#print axioms RBT.Claims.swap_bc.bug_soundness
#print axioms RBT.Claims.swap_bc.fix_correctness
#print axioms RBT.Claims.swap_bc.fix_soundness
#print axioms RBT.Claims.swap_bc.footprint_exact
