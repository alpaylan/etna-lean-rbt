/-!
# ETNA RBT: the declarations every variant shares

Port of `etna-rocq-rbt/Src/Impl.v` (80901a5e; `workloads/Coq/RBT/Src/Impl.v` of
github.com/jwshii/etna). `Color` and `Tree` are kept out of `Impl.lean`, so the correct code
and every mutant share them (and statements such as `Sb.insert x = Sf.insert x` about a mutant
`Sb` and the correct code `Sf` are well typed).
-/

namespace RBT

/-- Node colours of a red-black tree: red (`R`) or black (`B`). -/
inductive Color where
  | R
  | B
  deriving Repr, DecidableEq, Inhabited

/-- Red-black trees with `Int` keys and values (`E` is the empty leaf). -/
inductive Tree where
  | E
  | T : Color → Tree → Int → Int → Tree → Tree
  deriving Repr, DecidableEq, Inhabited

/-- The fuel of `_join` and `del`. In Impl.v it is `Axiom fuel : nat. Extract Constant fuel =>
"100000".`; here it is a definition with the extracted value (no axiom). -/
def fuel : Nat := 100000

end RBT
