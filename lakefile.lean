import Lake
open Lake DSL

package «etna-lean-rbt» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "f72e65236e8881ec5813c2615525ee85e03bdfa0"

/-- The RBT workload: the implementation with its mutants as marauders variations (`Impl`),
the properties (`Spec`), the strategies and the runner's workload (`Registry`). Only these
`EtnaLean.RBT.*` modules belong to this package; `EtnaLean.{Prop,Test,Runner}` come from
etna-lean-lib. -/
@[default_target] lean_lib EtnaLean where
  roots := #[`EtnaLean.RBT.Base, `EtnaLean.RBT.Impl, `EtnaLean.RBT.Props, `EtnaLean.RBT.SpecLib,
    `EtnaLean.RBT.Spec, `EtnaLean.RBT.Strategies, `EtnaLean.RBT.Registry]

/-- The ETNA runner: `lake exe etna RBT active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna where
  root := `Main

/-- The code the proofs are about, side by side: `Impl.lean`'s marauders variants expanded one
per namespace (`Sf`: none active; `Sb_<m>`: `m` active) and `Spec.lean` over each. -/
@[default_target] lean_lib RBTVariants where
  roots := #[`EtnaLean.RBT.Variants.SpecSf]
  globs := #[.submodules `EtnaLean.RBT.Variants]

/-- The correctness library for the correct code `RBT.Sf` (`Lib/Axioms.lean` is checked with
`lake lean`, not built). -/
@[default_target] lean_lib RBTLib where
  roots := #[`EtnaLean.RBT.Lib.AList, `EtnaLean.RBT.Lib.Tree, `EtnaLean.RBT.Lib.Sf]
  globs := #[.one `EtnaLean.RBT.Lib.AList, .one `EtnaLean.RBT.Lib.Tree, .one `EtnaLean.RBT.Lib.Sf]

/-! The claims, one library per mutant: two RBT claim modules cannot be imported together
(Lean 4.36 elaborates duplicate `_sparseCasesOn` declarations for `RBT.Sf.balance`), so each
mutant's `Pred` and `Claims` are their own target. (`Claims/<m>/Axioms.lean` is checked with
`lake lean`, not built.) -/

@[default_target] lean_lib «RBTClaims_delete_4» where
  roots := #[`EtnaLean.RBT.Claims.delete_4.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.delete_4.Pred, .one `EtnaLean.RBT.Claims.delete_4.Claims]

@[default_target] lean_lib «RBTClaims_delete_5» where
  roots := #[`EtnaLean.RBT.Claims.delete_5.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.delete_5.Pred, .one `EtnaLean.RBT.Claims.delete_5.Claims]

@[default_target] lean_lib «RBTClaims_insert_1» where
  roots := #[`EtnaLean.RBT.Claims.insert_1.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.insert_1.Pred, .one `EtnaLean.RBT.Claims.insert_1.Claims]

@[default_target] lean_lib «RBTClaims_insert_2» where
  roots := #[`EtnaLean.RBT.Claims.insert_2.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.insert_2.Pred, .one `EtnaLean.RBT.Claims.insert_2.Claims]

@[default_target] lean_lib «RBTClaims_insert_3» where
  roots := #[`EtnaLean.RBT.Claims.insert_3.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.insert_3.Pred, .one `EtnaLean.RBT.Claims.insert_3.Claims]

@[default_target] lean_lib «RBTClaims_miscolor_balLeft» where
  roots := #[`EtnaLean.RBT.Claims.miscolor_balLeft.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.miscolor_balLeft.Pred, .one `EtnaLean.RBT.Claims.miscolor_balLeft.Claims]

@[default_target] lean_lib «RBTClaims_miscolor_balRight» where
  roots := #[`EtnaLean.RBT.Claims.miscolor_balRight.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.miscolor_balRight.Pred, .one `EtnaLean.RBT.Claims.miscolor_balRight.Claims]

@[default_target] lean_lib «RBTClaims_miscolor_delete» where
  roots := #[`EtnaLean.RBT.Claims.miscolor_delete.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.miscolor_delete.Pred, .one `EtnaLean.RBT.Claims.miscolor_delete.Claims]

@[default_target] lean_lib «RBTClaims_miscolor_insert» where
  roots := #[`EtnaLean.RBT.Claims.miscolor_insert.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.miscolor_insert.Pred, .one `EtnaLean.RBT.Claims.miscolor_insert.Claims]

@[default_target] lean_lib «RBTClaims_miscolor_join_1» where
  roots := #[`EtnaLean.RBT.Claims.miscolor_join_1.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.miscolor_join_1.Pred, .one `EtnaLean.RBT.Claims.miscolor_join_1.Claims]

@[default_target] lean_lib «RBTClaims_miscolor_join_2» where
  roots := #[`EtnaLean.RBT.Claims.miscolor_join_2.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.miscolor_join_2.Pred, .one `EtnaLean.RBT.Claims.miscolor_join_2.Claims]

@[default_target] lean_lib «RBTClaims_no_balance_insert_1» where
  roots := #[`EtnaLean.RBT.Claims.no_balance_insert_1.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.no_balance_insert_1.Pred, .one `EtnaLean.RBT.Claims.no_balance_insert_1.Claims]

@[default_target] lean_lib «RBTClaims_no_balance_insert_2» where
  roots := #[`EtnaLean.RBT.Claims.no_balance_insert_2.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.no_balance_insert_2.Pred, .one `EtnaLean.RBT.Claims.no_balance_insert_2.Claims]

@[default_target] lean_lib «RBTClaims_swap_bc» where
  roots := #[`EtnaLean.RBT.Claims.swap_bc.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.swap_bc.Pred, .one `EtnaLean.RBT.Claims.swap_bc.Claims]

@[default_target] lean_lib «RBTClaims_swap_cd» where
  roots := #[`EtnaLean.RBT.Claims.swap_cd.Claims]
  globs := #[.one `EtnaLean.RBT.Claims.swap_cd.Pred, .one `EtnaLean.RBT.Claims.swap_cd.Claims]
