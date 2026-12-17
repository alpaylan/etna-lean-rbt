import EtnaLean.RBT.Claims.insert_2.Claims
/-!
# Axioms of the RBT/insert_2 claims

Every claim must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`. Check with
`lake lean EtnaLean/RBT/Claims/insert_2/Axioms.lean` (not part of the `EtnaLean` build).
-/

#print axioms RBT.Claims.insert_2.bug_soundness
#print axioms RBT.Claims.insert_2.fix_correctness
#print axioms RBT.Claims.insert_2.fix_soundness
#print axioms RBT.Claims.insert_2.footprint_exact
