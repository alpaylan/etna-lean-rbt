import EtnaLean.RBT.Spec
import EtnaLean.RBT.Strategies
/-!
# ETNA RBT: the workload for the runner

One variant, `active`: the code currently active in `Impl.lean` (the correct code, or the
mutant activated with `marauders set`).
-/

namespace RBT

def workload : Etna.Workload where
  name := "RBT"
  variants := ["active"]
  strategies := Strategies.strategies.map (·.name)
  tests v s := do
    guard (v == "active")
    let st ← Strategies.strategies.find? (·.name == s)
    pure (Strategies.tests st Spec.props)

end RBT
