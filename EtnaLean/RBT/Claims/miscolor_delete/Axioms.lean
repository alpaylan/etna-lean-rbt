import EtnaLean.RBT.Claims.miscolor_delete.Claims
/-!
# Axioms of the RBT/miscolor_delete claims

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/RBT/Claims/miscolor_delete/Axioms.lean` (not part of the build).
-/

-- BS
#print axioms RBT.Claims.miscolor_delete.bug_soundness
-- FC
#print axioms RBT.Claims.miscolor_delete.fix_correctness
#print axioms RBT.Claims.miscolor_delete.fix_correctness_refuted_without_fuel
-- FS
#print axioms RBT.Claims.miscolor_delete.fix_soundness_refuted
-- FS quantified: refinement
#print axioms RBT.Claims.miscolor_delete.fix_refinement
-- FS quantified: projection α = (toList, isRBT)
#print axioms RBT.Claims.miscolor_delete.P_iff_POut
#print axioms RBT.Claims.miscolor_delete.Pf_iff_POut
#print axioms RBT.Claims.miscolor_delete.POut_congr_alpha
#print axioms RBT.Claims.miscolor_delete.fix_soundness_alpha
#print axioms RBT.Claims.miscolor_delete.fix_soundness_P
-- FS quantified: exact pure-input footprint r = !missOrRedAlongPath
#print axioms RBT.Claims.miscolor_delete.footprint_sound
#print axioms RBT.Claims.miscolor_delete.footprint_exact
#print axioms RBT.Claims.miscolor_delete.footprint_exact_refuted_without_fuel
#print axioms RBT.Claims.miscolor_delete.not_footprint_of_member
#print axioms RBT.Claims.miscolor_delete.not_footprint_not_member
#print axioms RBT.Claims.miscolor_delete.collateral_passes_P
