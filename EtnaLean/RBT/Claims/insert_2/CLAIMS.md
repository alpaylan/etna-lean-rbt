# RBT/insert_2 claims
b: A BST search for `x.k` in `x.t` must turn right at some node `(y, vy)` on the left spine of `x.t` (the highest left-spine node with `y ≤ x.k` exists and satisfies `y < x.k`), and either `vy ≠ x.v` or `(x.k, x.v)` is not already bound in `toList x.t`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.insert_2.bug_soundness` | `Valid x → member x = true → ¬ P x`. `L_find_sb_ins_of_rightTurnNode` shows that when `rightTurnNode t k = some (y, vy)` on a BST, `y < k`, `L_find y (toList t) = some vy`, and `L_find k2 (toList (Sb_insert_2.ins k v t)) = if y = k2 then some v else L_find k2 (toList t)`. Comparing `L_find` on both sides of `prop_InsertModel` at `k2 = y` (when `vy ≠ v`) or `k2 = k` (when `(k, v) ∉ toList t`, via `mem_of_L_find_eq_some`) refutes `InsertModel`. Uses only `isBST`. |
| FC | PROVED | `RBT.Claims.insert_2.fix_correctness` | `Valid x → member x = true → Pf x`, directly from `RBT.SpecSf.prop_InsertPost_valid` and `RBT.SpecSf.prop_InsertModel_valid`. |
| FS | PROVED | `RBT.Claims.insert_2.fix_soundness` | `Valid x → member x = false → Sb_insert_2.insert x.k x.v x.t = Sf.insert x.k x.v x.t`. By induction along the left spine (`sb_ins_eq_sf_ins`), the two diverge only at a right-turn node `k' < k`, where `member x = false` gives `v' = v` and `(k, v) ∈ toList r`. On a BST with `noRedRed`, re-inserting an existing binding leaves `r` unchanged (`sf_ins_of_mem_toList`) because `Sf.balance` is a no-op when both subtrees satisfy `noRedRed` (`sf_balance_eq_T_of_noRedRed`). |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `RBT.Claims.insert_2.footprint_exact` | Extra result: `Valid x → member x = true → Sb_insert_2.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t`. Together with `fix_soundness`, the pure input condition `¬ member` is the exact footprint (`¬r = b`, no collateral change outside `b`, no predicate misses). |

effort: BS 72 lines (+ 20 lines of BS-only helpers, 15 lines shared `rightTurnNode` lemmas), FS 92 lines (+ 10 lines for `footprint_exact`, + 19 lines of FS-only helpers, 15 lines shared `rightTurnNode` lemmas; 265 lines total in `Claims.lean`); BS/FS uses Sf correctness? no for BS and FS (both use only `SpecLib`, `Lib/AList`, and `Lib/Tree`, plus raw `Variants/Sf.lean` definitions for FS; FC uses `SpecSf.prop_InsertPost_valid` and `SpecSf.prop_InsertModel_valid`, and the bonus `footprint_exact` uses `fix_correctness`).

axioms:
```
'RBT.Claims.insert_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.insert_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.insert_2.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.insert_2.footprint_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: Very little. Refuting `InsertModel` via `L_find` on `toList` avoids reasoning about `find`, `InsertPost`, `sorted`, or `Sf` correctness entirely in BS; the key observation is that when descending left (`k < k'`), `(if y = k2 then some v else L_find k2 (toList l)).or rest` automatically equals `some v` at `k2 = y` and `L_find k2 (toList t)` elsewhere. For FS, unlike plain BSTs, RBT `ins` calls `balance` on the way back up, so `noRedRed` from `Valid` is genuinely needed to show `Sf.balance` is a no-op on already-valid subtrees (`sf_balance_eq_T_of_noRedRed`) and hence `Sf.ins` is the identity on existing bindings.
