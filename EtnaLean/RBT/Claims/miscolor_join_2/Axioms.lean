import EtnaLean.RBT.Claims.miscolor_join_2.Claims
/-!
# Axioms of the RBT/miscolor_join_2 claims

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/RBT/Claims/miscolor_join_2/Axioms.lean` (not part of the build).
-/

-- BS
#print axioms RBT.Claims.miscolor_join_2.bug_soundness
-- FC
#print axioms RBT.Claims.miscolor_join_2.fix_correctness
#print axioms RBT.Claims.miscolor_join_2.fix_correctness_refuted_without_fuel
-- FS
#print axioms RBT.Claims.miscolor_join_2.fix_soundness_refuted
-- FS quantified: projection α
#print axioms RBT.Claims.miscolor_join_2.fix_soundness_alpha
#print axioms RBT.Claims.miscolor_join_2.P_iff_P_out
#print axioms RBT.Claims.miscolor_join_2.Pf_iff_P_out
#print axioms RBT.Claims.miscolor_join_2.P_out_congr_alpha
#print axioms RBT.Claims.miscolor_join_2.fix_soundness_P
-- FS quantified: exact footprint r_fp
#print axioms RBT.Claims.miscolor_join_2.footprint_sound
#print axioms RBT.Claims.miscolor_join_2.footprint_exact
#print axioms RBT.Claims.miscolor_join_2.footprint_exact_refuted_without_fuel
#print axioms RBT.Claims.miscolor_join_2.not_r_of_member
#print axioms RBT.Claims.miscolor_join_2.not_r_not_member
#print axioms RBT.Claims.miscolor_join_2.collateral_iff
