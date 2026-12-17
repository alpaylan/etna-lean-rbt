# RBT: bug-quantification proofs

This branch adds, to the RBT workload on `main`, the blind predicates and the claims for each
of the 15 mutants, the correctness library for the correct code `RBT.Sf`, and the code they
are about, side by side:

```
EtnaLean/RBT/Variants/            Sf, Sb_<m>: the code; SpecSf, SpecSb_<m>: its properties
EtnaLean/RBT/Lib/                 correctness library for RBT.Sf (AList, Tree, Sf; Axioms.lean)
EtnaLean/RBT/Claims/<m>/Pred.lean      the blind predicate b (`member`), with Input, Valid, P, Pf
EtnaLean/RBT/Claims/<m>/Claims.lean    the claims (BS, FC, FS, FS quantified)
EtnaLean/RBT/Claims/<m>/CLAIMS.md      per-mutant statement of b, status table, notes, axioms
EtnaLean/RBT/Claims/<m>/Axioms.lean    #print axioms for every main theorem (lake lean <file>)
axioms.txt                        the output of every Axioms.lean (16 files)
```

`Variants/Sf.lean` and `Variants/Sb_<m>.lean` are the marauders variants of `Impl.lean` (none
active, and `m` active) expanded one per namespace (`RBT.Sf`, `RBT.Sb_<m>`), with `Spec.lean`
over each in `Variants/Spec<variant>.lean`; they are ordinary committed sources, copied from
the port.

Claims, per mutant `m` with predicate `b = member` over valid inputs: **BS** (bug soundness,
`b → ¬P(Sb)`), **FC** (fix correctness, `b → P(Sf)`), **FS** (fix soundness, `¬b → Sb = Sf`),
and, when FS is refuted, **FS quantified** (a projection `α` with a factoring lemma, and an
exact footprint `r` of where the fix changes the output). PROVED: unconditionally; RESTRICTED:
under the stated bound, and refuted without it; REFUTED: a counterexample is proved.

## Summary (from the port's status, 2026-12-15)

- **Blind packets** (`../blind-lean/RBT/<m>/`, `tools/blind_rbt.py`): valid RBTs generated
  directly by black height (`genRbt`, zero `insert`/`balance` code leaked), 35,506 valid inputs
  per packet. All 15 authors finished with **15/15 exact** predicates, 0 out-of-packet accesses,
  and 0 `Impl` calls.
- **Correct-code library** (`EtnaLean/RBT/Lib/`): **1,653 lines** (`AList` 283, `Tree` 179,
  `Sf` 1,153, `Axioms` 38).
- **Claims** (`EtnaLean/RBT/Claims/<m>/`, **10,617 lines** total, median 521 / min 130 / max
  1,744):
  - **BS**: **15/15 PROVED** unconditionally (no fuel bound needed, since fuel exhaustion returns
    `none` which falsifies `Delete*`).
  - **FC**: 8/8 insert/balance PROVED; 7/7 delete RESTRICTED (`2 * Sf.size t < fuel`), symbolically
    refuted without the bound.
  - **FS**: 11 PROVED (`insert_1..3`, `miscolor_insert`, `no_balance_insert_1..2`, `swap_bc`,
    `swap_cd`, `delete_4`, `miscolor_balLeft`, `miscolor_balRight`), 1 RESTRICTED (`delete_5`,
    `2 * height t < fuel`), 3 REFUTED (`miscolor_delete`, `miscolor_join_1`, `miscolor_join_2`).
  - **FS quantified (the 3 refuted)**: all 3 proved BOTH an unconditional projection `α =
    Option.map (toList, isRBT)` with factoring lemma AND a **clean pure-input exact footprint**
    (0 control-flow shadows), with `¬r ∖ b` = 100% color-only collateral changes at the root
    (0% predicate incompleteness).
  - **BS+FS vs `P(Sf)`**: 12/15 mutants are smaller than `RBT/Lib` (130–964 lines vs 1,653),
    and BS/FS never rely on `RBT.Lib.Sf` correctness theorems (only `SpecLib`/`Tree`/`AList`).

**Exact vs partial `b`.** All 15 RBT mutants are exact-`b` scenarios (they are part of the
headline "exact-`b`" group of the port: 6/8 BST + 15/15 RBT). **Audit:** 0 simulation flags in
`b`, 0 control-flow footprint shadows.

## Per mutant

`b`: exact on the checker population. Theorems: the `#print axioms` lines of
`Claims/<m>/Axioms.lean` (the library adds 26). Lines: `Claims/<m>/Claims.lean`.

| mutant | b | BS | FC | FS | theorems | lines |
|---|---|---|---|---|---|---|
| `delete_4` | exact | PROVED | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | PROVED | 5 | 469 |
| `insert_1` | exact | PROVED | PROVED | PROVED | 4 | 130 |
| `insert_2` | exact | PROVED | PROVED | PROVED | 4 | 265 |
| `insert_3` | exact | PROVED | PROVED | PROVED | 4 | 143 |
| `delete_5` | exact | PROVED | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | RESTRICTED (`2 * height x.t < fuel`, corollary `2 * Sf.size x.t < fuel`); REFUTED without it | 7 | 825 |
| `miscolor_insert` | exact | PROVED | PROVED | PROVED | 4 | 211 |
| `miscolor_delete` | exact | PROVED | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | REFUTED | 16 | 1357 |
| `miscolor_balLeft` | exact | PROVED | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | PROVED | 7 | 964 |
| `miscolor_balRight` | exact | PROVED | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | PROVED | 5 | 910 |
| `miscolor_join_1` | exact | PROVED | RESTRICTED (`2 * RBT.Sf.size x.t < fuel`); REFUTED without it | REFUTED | 17 | 1744 |
| `miscolor_join_2` | exact | PROVED | RESTRICTED (`2 * Sf.size x.t < fuel`); REFUTED without it | REFUTED | 15 | 1490 |
| `no_balance_insert_1` | exact | PROVED | PROVED | PROVED | 4 | 419 |
| `no_balance_insert_2` | exact | PROVED | PROVED | PROVED | 4 | 472 |
| `swap_bc` | exact | PROVED | PROVED | PROVED | 4 | 697 |
| `swap_cd` | exact | PROVED | PROVED | PROVED | 4 | 521 |

FS quantified for the refuted three (`CLAIMS.md`): `miscolor_delete`: refinement PROVED,
projection `α` PROVED, exact footprint sound (unconditional), exactness RESTRICTED
(`2 * Sf.size x.t < fuel`); `miscolor_join_1` and `miscolor_join_2`: projection `α` PROVED,
exact footprint sound PROVED (unconditional), exact direction RESTRICTED
(`2 * Sf.size x.t < fuel`), REFUTED without it.

## Checks

- `lake build` builds the workload (`EtnaLean`), the variants (`RBTVariants`), the library
  (`RBTLib`) and one library per mutant (`RBTClaims_<m>`). Lean 4.36 rejects importing two
  sibling RBT claim modules into one root file due to duplicate `_sparseCasesOn` elaborations of
  `RBT.Sf.balance`, so each claim module is its own Lake target.
- `axioms.txt`: `lake lean` on `Lib/Axioms.lean` and the 15 `Claims/<m>/Axioms.lean`:
  130 theorems, every one within `{propext, Classical.choice, Quot.sound}`. (`lake lean`
  passes Lake's module locations to `lean`; `lake env lean` does not work here: Lean looks
  every `EtnaLean.*` module up in etna-lean-lib's build directory, the first on `LEAN_PATH`
  with an `EtnaLean/` directory, and fails.)
- No `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `opaque`, `implemented_by`,
  `extern` in `EtnaLean/` (`grep -rnwE`; the one textual match is the word
  "axiom" in `Base.lean`'s doc comment on `fuel`, "(no axiom)").

`Pred.lean` and the claims are copied from the port (ephyra,
`experiments/semantic-diff/etna-lean`), where every `Pred.lean` is byte-identical to its blind
packet's predicate (imported verbatim by the port's `tools/import_pred.py`); the only changes
here are the imports (`EtnaLean.RBT.Gen.*` there, `EtnaLean.RBT.Variants.*` here), the
corresponding `Gen/` paths in comments, and the `Axioms.lean` headers (`lake lean`).
