import Lake
open Lake DSL

package «etna-lean-rbt-basalt» where

require «etna-lean-rbt» from ".."

require basalt from git "https://github.com/hgoldstein95/basalt" @ "ffca97ec79534b2f75b50058cfb8655a24416920"

/-- The RBT workload's properties under Basalt generators (`BasaltRbt.Gen`, `BasaltRbt.Props`). -/
@[default_target] lean_lib BasaltRbt where
  roots := #[`BasaltRbt.Gen, `BasaltRbt.Props]

/-- `lake exe etna_basalt RBT active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna_basalt where
  root := `BasaltRbt.Main
