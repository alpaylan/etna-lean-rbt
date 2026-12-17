# RBT/insert_1 claims
b: The input tree `x.t` contains at least one node whose key differs from `x.k` (equivalently on valid RBTs, `x.t` is neither empty nor a single-node tree with key `x.k`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.insert_1.bug_soundness` | `Valid x → member x = true → ¬ P x`. By `hasOtherKey_eq_true_iff`, `member x = true` yields `(k2, v2) ∈ toList x.t` with `k2 ≠ x.k`. Since `Sb_insert_1.insert` always returns `T B E x.k x.v E` (`sb_insert_eq`), `L_find k2` on `toList (Sb_insert_1.insert ...)` is `none`, whereas `L_find k2` on `L_insert (x.k, x.v) (deleteKey x.k (toList x.t))` equals `L_find k2 (toList x.t)` which is `isSome` (`L_find_isSome_of_mem`). Hence `prop_InsertModel` is `some false` (`sb_prop_InsertModel_fails`). |
| FC | PROVED | `RBT.Claims.insert_1.fix_correctness` | `Valid x → member x = true → Pf x`, directly from `SpecSf.prop_InsertPost_valid` and `SpecSf.prop_InsertModel_valid` (holds on every valid input, so b is not needed). |
| FS | PROVED | `RBT.Claims.insert_1.fix_soundness` | `Valid x → member x = false → Sb_insert_1.insert x.k x.v x.t = Sf.insert x.k x.v x.t`. On a BST whose keys are all `x.k`, `x.t` is `E` or `T c E x.k v' E` (`eq_E_or_single_of_keys_eq`); on both, `Sb_insert_1.insert` and `Sf.insert` (via `blacken`) return `T B E x.k x.v E`. `Valid` is needed: on the non-BST `T B (T B E 0 1 E) 0 2 E` with `k = 0`, `member` is `false` while `Sb_insert_1.insert` and `Sf.insert` differ. |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `RBT.Claims.insert_1.fix_changes_output` (extra) | Also proved: `Valid x → member x = true → Sb_insert_1.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t` (by `sb_prop_InsertModel_fails` vs `SpecSf.prop_InsertModel_valid`). Together with FS, `r = ¬b` is an exact, pure-input footprint (`¬r = b` exactly). |

effort: BS 18 lines (+ 21 shared helper lines), FS 34 lines (+ 8 lines for extra `fix_changes_output`); BS/FS uses Sf correctness? no for BS (uses only `RBT.Lib.AList` / `RBT.Lib.Tree` lemmas) and no for FS (uses only `RBT.Lib.Tree`: `isRBT_iff`, `isBST_T_iff`); extra `fix_changes_output` uses `SpecSf.prop_InsertModel_valid` from `RBT.Lib.Sf`.
axioms:
```
'RBT.Claims.insert_1.bug_soundness' depends on axioms: [propext, Quot.sound]
'RBT.Claims.insert_1.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.insert_1.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.insert_1.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```
what was hard: Very little, as OUTCOME.md predicted. Using `L_find` on `prop_InsertModel` (instead of `find` on `prop_InsertPost` or length arithmetic) kept BS short, avoided bridging `Sb_insert_1.find = Sf.find`, and avoided unpacking `isRBT` altogether. The one subtlety is that FS genuinely needs `Valid` (specifically `isBST`): `member` checks only that no key differs from `k`, so a non-BST can repeat `k` in a child where `Sb` discards the child and `Sf` preserves it.
