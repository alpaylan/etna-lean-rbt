# RBT/insert_3 claims
b: The input tree `x.t` already contains a node with key `x.k` bound to a value different from `x.v` (`hasKeyWithDifferentValue x.k x.v x.t`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.insert_3.bug_soundness` | via `prop_InsertModel_fails`: on a BST satisfying b, `Sb_insert_3.ins` preserves `toList` (`toList_Sb_ins_of_hasKeyWithDifferentValue`), so `toList (Sb.insert k v t) = toList t`, which contains `(k, w)` with `w ≠ v` and cannot equal `L_insert (k, v) (deleteKey k (toList t))`; hence `prop_InsertModel` returns `some false`. |
| FC | PROVED | `RBT.Claims.insert_3.fix_correctness` | directly from `RBT.SpecSf.prop_InsertPost_valid` and `RBT.SpecSf.prop_InsertModel_valid` (holds on every valid input, not just b). |
| FS | PROVED | `RBT.Claims.insert_3.fix_soundness` | via `Sb_ins_eq_Sf_ins`: off b, every node with key `k` already holds `v`, so `Sb_insert_3.ins` and `Sf.ins` (and hence `insert`) return the exact same tree; `Valid` is not needed. |
| FS quantified (if FS is refuted) | n/a (FS PROVED) | `RBT.Claims.insert_3.fix_changes_output` (extra) | FS holds as stated (`Sb x = Sf x` off b). Also proved `fix_changes_output`: `Valid x → member x = true → Sb x ≠ Sf x`, so `r = ¬b` is an exact, pure-input footprint (`¬r = b` exactly). |

effort: BS 63 lines, FS 29 lines (+ 12 lines bonus `fix_changes_output` = 41 lines); BS/FS uses Sf correctness? no — BS uses only basic `SpecLib`/`Lib.Tree`/`Lib.AList` lemmas (`isRBT_iff`, `isBST_T_iff`, `mem_L_insert`, `mem_deleteKey`), and FS uses no library lemmas at all. (Only FC and the bonus `fix_changes_output` call `SpecSf.prop_Insert*_valid`.)
axioms:
```
'RBT.Claims.insert_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.insert_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.insert_3.fix_soundness' depends on axioms: [propext, Quot.sound]
'RBT.Claims.insert_3.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```
what was hard: very little. Refuting `prop_InsertModel` (rather than `prop_InsertPost`) kept BS completely independent of `RBT.Lib.Sf` and needed only the BST part of `isRBT` (`isBST_T_iff`) to steer the recursive descent of `Sb_insert_3.ins` toward the witness node found by the all-nodes search `hasKeyWithDifferentValue`. Because `Sb_insert_3.balance` and `Sf.balance` are definitionally equal, `Sb_balance_eq_Sf_balance` discharged by `rfl`, making FS a direct structural induction without `Valid`.
