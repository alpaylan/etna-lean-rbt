import EtnaLean.Prop
import EtnaLean.RBT.Props
import EtnaLean.RBT.SpecLib
import EtnaLean.RBT.Variants.Sb_no_balance_insert_1
-- RBT/Spec.lean over RBT/Impl.lean with marauders variant `no_balance_insert_1` active, in namespace RBT.SpecSb_no_balance_insert_1; kept for the proofs.
set_option linter.unusedVariables false
/-!
# ETNA RBT: the properties

The 10 properties of `etna-rocq-rbt/Src/Spec.v` (80901a5e; `workloads/Coq/RBT/Src/Spec.v` of
github.com/jwshii/etna), ported line by line; its reference functions (`isRBT`, `toList`,
`L_insert`, `deleteKey`, ...) are in `SpecLib.lean`, shared by every variant. Whenever `delete`
returns `none`, the property evaluates to `false` (not a discard), as in `etna-rocq-rbt`.
-/

namespace RBT.SpecSb_no_balance_insert_1
open RBT Color Tree RBT.SpecLib RBT.Sb_no_balance_insert_1 Etna

/-! ## Validity properties -/

def prop_InsertValid (t : Tree) (k v : Int) : Option Bool :=
  isRBT t -=> isRBT (insert k v t)

def prop_DeleteValid (t : Tree) (k : Int) : Option Bool :=
  isRBT t -=>
    match delete k t with
    | none => false
    | some t' => isRBT t'

/-! ## Postcondition properties -/

def prop_InsertPost (t : Tree) (k k' v : Int) : Option Bool :=
  isRBT t -=>
    (let v' := find k' (insert k v t)
     if k = k' then v' ==? some v else v' ==? find k' t)

def prop_DeletePost (t : Tree) (k k' : Int) : Option Bool :=
  isRBT t -=>
    match delete k t with
    | none => false
    | some t' => find k' t' ==? if k = k' then none else find k' t

/-! ## Model-based properties -/

def prop_InsertModel (t : Tree) (k v : Int) : Option Bool :=
  isRBT t -=> (toList (insert k v t) ==? L_insert (k, v) (deleteKey k (toList t)))

def prop_DeleteModel (t : Tree) (k : Int) : Option Bool :=
  isRBT t -=>
    match delete k t with
    | none => false
    | some t' => toList t' ==? deleteKey k (toList t)

/-! ## Metamorphic properties -/

def prop_InsertInsert (t : Tree) (k k' v v' : Int) : Option Bool :=
  isRBT t -=>
    (toList (insert k v (insert k' v' t)) ==?
      toList (if k = k' then insert k v t else insert k' v' (insert k v t)))

def prop_InsertDelete (t : Tree) (k k' v : Int) : Option Bool :=
  isRBT t -=>
    match delete k' t with
    | none => false
    | some t' =>
      match delete k' (insert k v t) with
      | none => false
      | some t'' =>
        toList (insert k v t') ==? toList (if k = k' then insert k v t else t'')

def prop_DeleteInsert (t : Tree) (k k' v' : Int) : Option Bool :=
  isRBT t -=>
    match delete k (insert k' v' t) with
    | none => false
    | some t' =>
      match delete k t with
      | none => false
      | some t'' =>
        let t''' := insert k' v' t''
        toList t' ==? toList (if k = k' then t'' else t''')

def prop_DeleteDelete (t : Tree) (k k' : Int) : Option Bool :=
  isRBT t -=>
    match delete k' t with
    | none => false
    | some t' =>
      match delete k t' with
      | none => false
      | some t'' =>
        match delete k t with
        | none => false
        | some t1' =>
          match delete k' t1' with
          | none => false
          | some t1'' => toList t'' ==? toList t1''

/-- The variant's properties, for the runner and the strategies. -/
def props : Props where
  InsertValid := prop_InsertValid
  DeleteValid := prop_DeleteValid
  InsertPost := prop_InsertPost
  DeletePost := prop_DeletePost
  InsertModel := prop_InsertModel
  DeleteModel := prop_DeleteModel
  InsertInsert := prop_InsertInsert
  InsertDelete := prop_InsertDelete
  DeleteInsert := prop_DeleteInsert
  DeleteDelete := prop_DeleteDelete

end RBT.SpecSb_no_balance_insert_1
