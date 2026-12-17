import EtnaLean.Prop
import EtnaLean.RBT.Base
/-!
# ETNA RBT: the specification's reference functions

The functions of `etna-rocq-rbt/Src/Spec.v` that do not depend on the code under test:
the BST, red-red and black-height invariants (`isRBT`), the in-order bindings (`toList`), and
the sorted-list model (`deleteKey`, `L_insert`). Shared by every variant so claims about `Sb`
and `Sf` speak about the same definitions.
-/

namespace RBT.SpecLib
open RBT Color Tree Etna

def every (p : Int → Bool) : Tree → Bool
  | E => true
  | T _ a x _ b => p x && every p a && every p b

def isBST : Tree → Bool
  | E => true
  | T _ a x _ b =>
    every (fun y => decide (y < x)) a && every (fun y => decide (x < y)) b && isBST a && isBST b

def blackRoot : Tree → Bool
  | T R _ _ _ _ => false
  | _ => true

/-- "No red node has a red parent." -/
def noRedRed : Tree → Bool
  | E => true
  | T B a _ _ b => noRedRed a && noRedRed b
  | T R a _ _ b => blackRoot a && blackRoot b && noRedRed a && noRedRed b

def isBlack : Color → Int
  | B => 1
  | R => 0

/-- Helper of `consistentBlackHeight`: `(valid, blackHeight)` of every subtree. -/
def blackHeightGo : Tree → Bool × Int
  | E => (true, 1)
  | T rb a _ _ b =>
    let (aBool, aHeight) := blackHeightGo a
    let (bBool, bHeight) := blackHeightGo b
    (aBool && bBool && decide (aHeight = bHeight), aHeight + isBlack rb)

/-- "Every path from the root to an empty node contains the same number of black nodes." -/
def consistentBlackHeight (t : Tree) : Bool := (blackHeightGo t).1

def isRBT (t : Tree) : Bool :=
  isBST t && consistentBlackHeight t && noRedRed t

def color_eqb : Color → Color → Bool
  | R, R => true
  | B, B => true
  | _, _ => false

def tree_eqb : Tree → Tree → Bool
  | E, E => true
  | T c l k v r, T c' l' k' v' r' =>
    color_eqb c c' && decide (k = k') && decide (v = v') && tree_eqb l l' && tree_eqb r r'
  | _, _ => false

def toList : Tree → List (Int × Int)
  | E => []
  | T _ l k v r => toList l ++ [(k, v)] ++ toList r

def deleteKey (k : Int) (l : List (Int × Int)) : List (Int × Int) :=
  l.filter (fun x => !decide (x.1 = k))

def L_insert (kv : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [kv]
  | (k, v) :: xs =>
    if kv.1 = k then (kv.1, kv.2) :: xs
    else if kv.1 < k then (kv.1, kv.2) :: (k, v) :: xs
    else (k, v) :: L_insert kv xs

def sizeRBT (t : Tree) : Nat := (toList t).length

end RBT.SpecLib
