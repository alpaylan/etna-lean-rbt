import Lake
open Lake DSL

package «etna-lean-rbt» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "2b07cafe303a10f11518c58ab7f6f67503208d73"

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
