import EtnaLean.RBT.Lib.Sf
/-!
# Axioms of the correctness library for `RBT.Sf`

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/RBT/Lib/Axioms.lean` (not part of the `EtnaLean` build).
-/

-- 1. isRBT decomposition, BST / sorted / L_find, and find
#print axioms RBT.SpecLib.every_eq_true
#print axioms RBT.SpecLib.isBST_T_iff
#print axioms RBT.SpecLib.sorted_toList
#print axioms RBT.SpecLib.isBST_iff_sorted_toList
#print axioms RBT.SpecLib.eq_of_sorted_of_L_find_eq
#print axioms RBT.SpecLib.noRedRed_T_iff
#print axioms RBT.SpecLib.blackHeightGo_snd
#print axioms RBT.SpecLib.consistentBlackHeight_T_iff
#print axioms RBT.SpecLib.isRBT_iff
#print axioms RBT.Sf.find_eq_L_find
-- 2. insert
#print axioms RBT.Sf.isRBT_insert
#print axioms RBT.Sf.toList_insert
#print axioms RBT.Sf.find_insert
-- 3. delete
#print axioms RBT.Sf.toList_join_
#print axioms RBT.Sf.toList_del
#print axioms RBT.Sf.balLeft_inv
#print axioms RBT.Sf.balRight_inv
#print axioms RBT.Sf.join_inv
#print axioms RBT.Sf.del_inv
#print axioms RBT.Sf.delete_correct
-- 4. SpecSf property theorems on valid inputs
#print axioms RBT.SpecSf.prop_InsertValid_valid
#print axioms RBT.SpecSf.prop_InsertPost_valid
#print axioms RBT.SpecSf.prop_InsertModel_valid
#print axioms RBT.SpecSf.prop_DeleteValid_valid
#print axioms RBT.SpecSf.prop_DeletePost_valid
#print axioms RBT.SpecSf.prop_DeleteModel_valid
