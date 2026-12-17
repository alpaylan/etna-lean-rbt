import EtnaLean.RBT.Variants.Sb_miscolor_insert
import EtnaLean.RBT.Variants.SpecSb_miscolor_insert
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/miscolor_insert: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/miscolor_insert/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_miscolor_insert`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.miscolor_insert
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  v : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_miscolor_insert
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  Holds (prop_InsertValid x.t x.k x.v)
end

section
open RBT.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  Holds (prop_InsertValid x.t x.k x.v)
end

/-! ## The blind predicate (verbatim) -/

/-- `t` is non-empty (`t ≠ E`). -/
def nonEmpty : Tree → Bool
  | E => false
  | T _ _ _ _ _ => true

/-- `k` does not occur as a key anywhere in `t`. -/
def keyAbsent (k : Int) (t : Tree) : Bool :=
  every (fun y => decide (y ≠ k)) t

/-- `b(x)`: `t` is non-empty and does not already contain the key `k`. -/
def member (x : Input) : Bool :=
  nonEmpty x.t && keyAbsent x.k x.t


end RBT.Claims.miscolor_insert
