import EtnaLean.RBT.Variants.Sb_swap_cd
import EtnaLean.RBT.Variants.SpecSb_swap_cd
import EtnaLean.RBT.Variants.SpecSf
/-!
# RBT/swap_cd: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/RBT/swap_cd/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_swap_cd`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace RBT.Claims.swap_cd
open RBT Color Tree RBT.SpecLib Etna

structure Input where
  t : Tree
  k : Int
  v : Int
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isRBT x.t = true

section
open RBT.SpecSb_swap_cd
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop :=
  Holds (prop_InsertValid x.t x.k x.v) ∧ (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧
    Holds (prop_InsertModel x.t x.k x.v)
end

section
open RBT.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop :=
  Holds (prop_InsertValid x.t x.k x.v) ∧ (∀ k2, Holds (prop_InsertPost x.t x.k k2 x.v)) ∧
    Holds (prop_InsertModel x.t x.k x.v)
end

/-! ## The blind predicate (verbatim) -/

/-- `t` is a non-empty tree. -/
def isNonEmpty : Tree → Bool
  | E => false
  | T _ _ _ _ _ => true

/-- `k` is not in `t`, and the BST search path of `k` through `t` to its empty leaf
strictly alternates node colors starting with `expect` and ending with a red node above `E`
(or `t = E` when `expect = B`). -/
def alternatesPath (k : Int) : Color → Tree → Bool
  | B, E => true
  | B, T B l x _ r =>
    if k < x then alternatesPath k R l
    else if x < k then alternatesPath k R r
    else false
  | R, T R l x _ r =>
    if k < x then alternatesPath k B l
    else if x < k then alternatesPath k B r
    else false
  | _, _ => false

/-- `t` is a black node with a non-empty right subtree and a red left child where `k` takes
two left turns (`k < y < z`), and below that left-left subtree `k`'s BST search path to its
empty leaf strictly alternates `B, R, ..., B, R, E`. -/
def isSwapSiteAt (k : Int) : Tree → Bool
  | T B (T R a y _ _) z _ d =>
    decide (k < z) && decide (k < y) && isNonEmpty d && alternatesPath k B a
  | _ => false

/-- Along `k`'s BST search path in `t`, some node satisfies `isSwapSiteAt`. -/
def hasLeftLeftSwapSite (k : Int) : Tree → Bool
  | E => false
  | t@(T _ l x _ r) =>
    isSwapSiteAt k t ||
      if k < x then hasLeftLeftSwapSite k l
      else if x < k then hasLeftLeftSwapSite k r
      else false

/-- `b(x)`: `k` is absent from `t`, and `k`'s BST search path in `t` passes through a black
node with a non-empty right subtree and a red left child, turning left at both, followed by
a strictly alternating `B, R, ..., B, R, E` path to the insertion leaf. -/
def member (x : Input) : Bool :=
  hasLeftLeftSwapSite x.k x.t


end RBT.Claims.swap_cd
