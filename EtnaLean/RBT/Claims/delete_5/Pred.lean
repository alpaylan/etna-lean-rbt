import EtnaLean.RBT.Variants.Sb_delete_5
import EtnaLean.RBT.Variants.SpecSb_delete_5
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/delete_5: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/delete_5/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_delete_5`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.delete_5
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_delete_5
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

/-- `hasKey k t` holds when key `k` occurs in tree `t`. -/
def hasKey (k : Int) : Tree → Bool
  | E => false
  | T _ l y _ r => decide (k = y) || hasKey k l || hasKey k r

/-- `member x` holds when `x.k` occurs in a proper subtree of `x.t` (i.e. `x.k` is a non-root key
of `x.t`). -/
def member (x : Input) : Bool :=
  match x.t with
  | E => false
  | T _ l _ _ r => hasKey x.k l || hasKey x.k r


end RBT.Claims.delete_5
