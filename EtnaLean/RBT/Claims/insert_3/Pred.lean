import EtnaLean.RBT.Variants.Sb_insert_3
import EtnaLean.RBT.Variants.SpecSb_insert_3
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/insert_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/insert_3/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_insert_3`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.insert_3
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  v : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_insert_3
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧ Holds (prop_InsertModel x.t x.k x.v)
end

section
open RBT.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧ Holds (prop_InsertModel x.t x.k x.v)
end

/-! ## The blind predicate (verbatim) -/

/-- True when `t` contains a node with key `k` and a value different from `v`. -/
def hasKeyWithDifferentValue (k v : Int) : Tree → Bool
  | E => false
  | T _ l y vy r =>
    (decide (y = k) && decide (vy ≠ v)) ||
      hasKeyWithDifferentValue k v l ||
      hasKeyWithDifferentValue k v r

/-- True when `x.t` already contains key `x.k` bound to a value different from `x.v`. -/
def member (x : Input) : Bool :=
  hasKeyWithDifferentValue x.k x.v x.t


end RBT.Claims.insert_3
