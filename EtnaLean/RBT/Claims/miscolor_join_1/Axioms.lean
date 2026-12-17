import EtnaLean.RBT.Claims.miscolor_join_1.Claims
/-!
# Axioms of the RBT/miscolor_join_1 claims

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/RBT/Claims/miscolor_join_1/Axioms.lean` (not part of the build).
-/

-- BS
#print axioms RBT.Claims.miscolor_join_1.bug_soundness
-- FC
#print axioms RBT.Claims.miscolor_join_1.fix_correctness
#print axioms RBT.Claims.miscolor_join_1.fix_correctness_refuted_without_fuel
-- FS
#print axioms RBT.Claims.miscolor_join_1.fix_soundness_refuted
-- FS quantified: exact footprint r_fp (pure input condition)
#print axioms RBT.Claims.miscolor_join_1.footprint_sound
#print axioms RBT.Claims.miscolor_join_1.footprint_exact
#print axioms RBT.Claims.miscolor_join_1.footprint_iff
#print axioms RBT.Claims.miscolor_join_1.footprint_exact_refuted_without_fuel
#print axioms RBT.Claims.miscolor_join_1.not_r_fp_of_member
#print axioms RBT.Claims.miscolor_join_1.not_r_fp_not_member
#print axioms RBT.Claims.miscolor_join_1.collateral_char
-- FS quantified: projection α and factoring lemma
#print axioms RBT.Claims.miscolor_join_1.fix_soundness_alpha
#print axioms RBT.Claims.miscolor_join_1.P_iff_deleteValidOut
#print axioms RBT.Claims.miscolor_join_1.Pf_iff_deleteValidOut
#print axioms RBT.Claims.miscolor_join_1.deleteValidOut_congr_alpha
#print axioms RBT.Claims.miscolor_join_1.P_iff_Pf_of_alpha
#print axioms RBT.Claims.miscolor_join_1.fix_soundness_P
