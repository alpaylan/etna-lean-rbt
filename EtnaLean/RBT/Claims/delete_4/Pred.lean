import EtnaLean.RBT.Variants.Sb_delete_4
import EtnaLean.RBT.Variants.SpecSb_delete_4
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/delete_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/delete_4/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_delete_4`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.delete_4
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_delete_4
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  (∀ k2, Holds (prop_DeletePost x.t x.k k2)) ∧ Holds (prop_DeleteModel x.t x.k)
end

section
open RBT.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  (∀ k2, Holds (prop_DeletePost x.t x.k k2)) ∧ Holds (prop_DeleteModel x.t x.k)
end

/-! ## The blind predicate (verbatim) -/

/-- True when `t` is non-empty and its root key differs from `k`. -/
def rootKeyDiffers (t : Tree) (k : Int) : Bool :=
  match t with
  | E => false
  | T _ _ y _ _ => k != y

/-- `b(x)`: `x.t` is non-empty and `x.k` is not the root key of `x.t`. -/
def member (x : Input) : Bool :=
  rootKeyDiffers x.t x.k


end RBT.Claims.delete_4
