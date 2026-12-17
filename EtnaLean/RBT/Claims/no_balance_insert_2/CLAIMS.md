# RBT/no_balance_insert_2 claims
b: The key `k` is not in `t`, and along the BST search path for `k` in `t` there is a black node where `k` steps right into a red child, followed down to the empty insertion leaf `E` by zero or more alternating pairs of (black node where `k` steps left into a red child, then that red child stepping left or right).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `RBT.Claims.no_balance_insert_2.bug_soundness` | `Valid x → member x = true → ¬ P x`. `leftRedChain_iff` characterizes when `Sb.ins k v t` turns a black-rooted `noRedRed` subtree red. When `hitsRightRedSpine k t = true`, `Bad_sb_ins` shows `Sb.ins k v t` contains a black node whose right child has a root red-red edge (`Bad`), which is preserved by `balance` on the left (`Bad_balance_left`) and `blacken` (`Bad_blacken`), forcing `noRedRed (Sb.insert k v t) = false` (`not_noRedRed_of_Bad`) and hence `prop_InsertValid = some false`. Only `noRedRed x.t = true` from `Valid x` is used (`isBST` and `consistentBlackHeight` are not needed). |
| FC | PROVED | `RBT.Claims.no_balance_insert_2.fix_correctness` | `Valid x → member x = true → Pf x`, directly from `SpecSf.prop_InsertValid_valid` (holds on every valid input; `member` is not used). |
| FS | PROVED | `RBT.Claims.no_balance_insert_2.fix_soundness` | `Valid x → member x = false → Sb_no_balance_insert_2.insert x.k x.v x.t = Sf.insert x.k x.v x.t`. Under `noRedRed t = true` and `hitsRightRedSpine k t = false`, `sb_ins_eq_sf_ins` proves `Sb.ins k v t = Sf.ins k v t`: at every right step from a black node, neither the left sibling (`noRedRed`) nor the right insertion result (`hasRootRR_sb_ins_of_blackRoot` if the right child is black-rooted, or `leftRedChain_iff` if it is red-rooted) has a root red-red edge, so `Sf.balance` does not rotate (`balance_eq_T_of_not_hasRootRR`). Only `noRedRed x.t = true` from `Valid x` is needed (without `noRedRed`, a left child with a root red-red edge triggers a rotation in `Sf.balance` on a right step even when `member x = false`). |
| FS quantified (if FS is refuted) | not needed (FS PROVED) | `RBT.Claims.no_balance_insert_2.fix_changes_output` (extra) | Also proved: `Valid x → member x = true → Sb_no_balance_insert_2.insert x.k x.v x.t ≠ Sf.insert x.k x.v x.t` (by BS + FC). Together with FS, `r = ¬ member` is an exact, pure-input footprint on valid RBTs (`¬r = b`, no collateral change outside `b` and no misses). |

effort: BS 131 lines, FS (+ quant) 106 lines (96 FS + 10 exact footprint), plus 204 shared helper lines (total `Claims.lean`: 472 lines, FC 6 lines); BS/FS uses Sf correctness? no (BS and FS use only `SpecLib`/`Tree.lean` invariants `isRBT_iff`, `noRedRed_T_B`, `noRedRed_T_R`, `noRedRed_T_iff`, `blackRoot_iff_colorOf`, `colorOf`; only FC and the extra `fix_changes_output` use `SpecSf.prop_InsertValid_valid` from `EtnaLean.RBT.Lib.Sf`).

axioms:
```
'RBT.Claims.no_balance_insert_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.no_balance_insert_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.no_balance_insert_2.fix_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RBT.Claims.no_balance_insert_2.fix_changes_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: Very little, matching `OUTCOME.md` and the Rocq proof guide. Two small Lean details made the proof clean: (1) defining `leftRedChain_iff` by pattern-matching structural recursion handles the two-step recursion onto `rl`/`rr` directly without needing strong induction; (2) in `Bad_sb_ins` and `sb_ins_eq_sf_ins`, when a black node's right child is `T R rl ry rvy rr`, observing that `hitsRightRedSpine k rl` / `hitsRightRedSpine k rr` equals `hitsRightRedSpine k (T R rl ry rvy rr)` lets the immediate structural IH on `r` apply directly, and `hitsRightRedSpine_T_B_of_blackRoot` merges the `r = E` and `r = T B ...` cases. Unlike the Rocq guide, FS did not need `Sf`'s `ins_invc` lemma because `hasRootRR_sb_ins_of_blackRoot` already rules out root red-red edges after rewriting by the IH.
