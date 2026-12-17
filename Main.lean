import EtnaLean.RBT.Registry
import EtnaLean.Runner
/-!
# The ETNA runner for the RBT workload

    lake exe etna RBT active <property|all> <strategy> [--seed N] [--size N] [--attempts N]
    lake exe etna list

See `Etna.runMain` (github.com/alpaylan/etna-lean-lib) for the output format.
-/

def main (args : List String) : IO UInt32 := Etna.runMain [RBT.workload] args
