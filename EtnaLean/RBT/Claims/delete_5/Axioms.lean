import EtnaLean.RBT.Claims.delete_5.Claims
/-!
# Axioms of the RBT/delete_5 claims

Each must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/RBT/Claims/delete_5/Axioms.lean` (not part of the build).
-/

-- BS
#print axioms RBT.Claims.delete_5.bug_soundness
-- FC (restricted + refutation without fuel)
#print axioms RBT.Claims.delete_5.fix_correctness
#print axioms RBT.Claims.delete_5.fix_correctness_refuted_without_fuel
-- FS (restricted + refutation without fuel)
#print axioms RBT.Claims.delete_5.fix_soundness_height
#print axioms RBT.Claims.delete_5.fix_soundness
#print axioms RBT.Claims.delete_5.fix_soundness_refuted_without_fuel
-- Exact footprint (under fuel bound)
#print axioms RBT.Claims.delete_5.footprint_exact
