import EtnaLean.RBT.Base
/-!
# ETNA RBT: the implementation, with its mutants

A line-by-line port of `etna-rocq-rbt/Src/Impl.v` (80901a5e; `workloads/Coq/RBT/Src/Impl.v` of
github.com/jwshii/etna), with all 15 mutants. (`no_balance_insert_2` uses `ins x vx b`, as in
`etna-rocq-rbt`, rather than `jwshii/etna`'s `insert x vx b`.)

Mutants are marauders variations (github.com/alpaylan/marauders, Lean comment syntax with the
marker `|`), so ETNA's tooling (`marauders`, etna-cli) can list and activate them:

- a line `/-| name -/` starts the variation `name` (named after the function it is in); the
  correct (base) code follows;
- each variant is a header line (`/-`, then `||`, the variant name, and `-/`), then its code in
  a block comment that opens with a line `/-|` and closes with a line `-/`;
- a line `/- |-/` ends the variation.

This file compiles as it stands: it is the correct code. `marauders set <m>` comments the base
out and uncomments variant `m` instead (`marauders reset` restores the base); `Spec.lean`, the
strategies and the runner test whatever code is active here.
-/

namespace RBT.Impl
open RBT Color Tree

def blacken : Tree → Tree
  | E => E
  | T _ a x vx b => T B a x vx b

def redden : Tree → Option Tree
  | T B a x vx b => some (T R a x vx b)
  | _ => none

def balance (col : Color) (tl : Tree) (key val : Int) (tr : Tree) : Tree :=
  match col, tl, key, val, tr with
  /-| balance_1 -/
  | B, T R (T R a x vx b) y vy c, z, vz, d => T R (T B a x vx b) y vy (T B c z vz d)
  /-|| swap_cd -/
  /-|
  | B, T R (T R a x vx b) y vy c, z, vz, d => T R (T B a x vx b) y vy (T B d z vz c)
  -/
  /- |-/
  | B, T R a x vx (T R b y vy c), z, vz, d => T R (T B a x vx b) y vy (T B c z vz d)
  /-| balance_2 -/
  | B, a, x, vx, T R (T R b y vy c) z vz d => T R (T B a x vx b) y vy (T B c z vz d)
  /-|| swap_bc -/
  /-|
  | B, a, x, vx, T R (T R b y vy c) z vz d => T R (T B a x vx c) y vy (T B b z vz d)
  -/
  /- |-/
  | B, a, x, vx, T R b y vy (T R c z vz d) => T R (T B a x vx b) y vy (T B c z vz d)
  | rb, a, x, vx, b => T rb a x vx b

def ins (x vx : Int) : Tree → Tree
  | E =>
    /-| ins_leaf -/
    T R E x vx E
    /-|| miscolor_insert -/
    /-|
    T B E x vx E
    -/
    /- |-/
  | T rb a y vy b =>
    /-| ins_node -/
    if x < y then balance rb (ins x vx a) y vy b
    else if y < x then balance rb a y vy (ins x vx b)
    else T rb a y vx b
    /-|| insert_1 -/
    /-|
    T R E x vx E
    -/
    /-|| insert_2 -/
    /-|
    if x < y then balance rb (ins x vx a) y vy b
    else T rb a y vx b
    -/
    /-|| insert_3 -/
    /-|
    if x < y then balance rb (ins x vx a) y vy b
    else if y < x then balance rb a y vy (ins x vx b)
    else T rb a y vy b
    -/
    /-|| no_balance_insert_1 -/
    /-|
    if x < y then T rb (ins x vx a) y vy b
    else if y < x then balance rb a y vy (ins x vx b)
    else T rb a y vx b
    -/
    /-|| no_balance_insert_2 -/
    /-|
    if x < y then balance rb (ins x vx a) y vy b
    else if y < x then T rb a y vy (ins x vx b)
    else T rb a y vx b
    -/
    /- |-/

def insert (key val : Int) (t : Tree) : Tree := blacken (ins key val t)

/-! Deletion, based on Kahrs / Untyped.hs. -/

def balLeft (tl : Tree) (k v : Int) (tr : Tree) : Option Tree :=
  match tl, k, v, tr with
  | T R a x vx b, y, vy, c => some (T R (T B a x vx b) y vy c)
  | bl, x, vx, T B a y vy b => some (balance B bl x vx (T R a y vy b))
  | bl, x, vx, T R (T B a y vy b) z vz c =>
    /-| balLeft -/
    do
      let c' ← redden c
      some (T R (T B bl x vx a) y vy (balance B b z vz c'))
    /-|| miscolor_balLeft -/
    /-|
    some (T R (T B bl x vx a) y vy (balance B b z vz c))
    -/
    /- |-/
  | _, _, _, _ => none

def balRight (tl : Tree) (k v : Int) (tr : Tree) : Option Tree :=
  match tl, k, v, tr with
  | a, x, vx, T R b y vy c => some (T R a x vx (T B b y vy c))
  | T B a x vx b, y, vy, bl => some (balance B (T R a x vx b) y vy bl)
  | T R a x vx (T B b y vy c), z, vz, bl =>
    /-| balRight -/
    do
      let a' ← redden a
      some (T R (balance B a' x vx b) y vy (T B c z vz bl))
    /-|| miscolor_balRight -/
    /-|
    some (T R (balance B a x vx b) y vy (T B c z vz bl))
    -/
    /- |-/
  | _, _, _, _ => none

def _join (t1 t2 : Tree) : Nat → Option Tree
  | 0 => none
  | f' + 1 =>
    match t1, t2 with
    | E, a => some a
    | a, E => some a
    | T R a x vx b, T R c y vy d =>
      match _join b c f' with
      | none => none
      | some (T R b' z vz c') =>
        /-| join_1 -/
        some (T R (T R a x vx b') z vz (T R c' y vy d))
        /-|| miscolor_join_1 -/
        /-|
        some (T R (T B a x vx b') z vz (T B c' y vy d))
        -/
        /- |-/
      | some bc => some (T R a x vx (T R bc y vy d))
    | T B a x vx b, T B c y vy d =>
      match _join b c f' with
      | none => none
      | some (T R b' z vz c') =>
        /-| join_2 -/
        some (T R (T B a x vx b') z vz (T B c' y vy d))
        /-|| miscolor_join_2 -/
        /-|
        some (T R (T R a x vx b') z vz (T R c' y vy d))
        -/
        /- |-/
      | some bc => balLeft a x vx (T B bc y vy d)
    | a, T R b x vx c => do
      let t' ← _join a b f'
      some (T R t' x vx c)
    | T R a x vx b, c => do
      let t' ← _join b c f'
      some (T R a x vx t')

def join (t1 t2 : Tree) : Option Tree := _join t1 t2 fuel

mutual
def del (x : Int) (s : Tree) : Nat → Option Tree
  | 0 => none
  | f' + 1 =>
    match s with
    | E => some E
    | T _ a y vy b =>
      /-| del -/
      if x < y then delLeft x a y vy b f'
      else if y < x then delRight x a y vy b f'
      else join a b
      /-|| delete_4 -/
      /-|
      if x < y then del x a f'
      else if y < x then del x b f'
      else join a b
      -/
      /-|| delete_5 -/
      /-|
      if y < x then delLeft x a y vy b f'
      else if x < y then delRight x a y vy b f'
      else join a b
      -/
      /- |-/

def delLeft (x : Int) (dl : Tree) (dy dvy : Int) (dr : Tree) : Nat → Option Tree
  | 0 => none
  | f' + 1 =>
    match dl with
    | T B al ax avx ar => do
      let t' ← del x (T B al ax avx ar) f'
      balLeft t' dy dvy dr
    | a => do
      let t' ← del x a f'
      some (T R t' dy dvy dr)

def delRight (x : Int) (dl : Tree) (dy dvy : Int) (dr : Tree) : Nat → Option Tree
  | 0 => none
  | f' + 1 =>
    match dr with
    | T B bl bx bvx br => do
      let t' ← del x (T B bl bx bvx br) f'
      balRight dl dy dvy t'
    | b => do
      let t' ← del x b f'
      some (T R dl dy dvy t')
end

def delete (x : Int) (t : Tree) : Option Tree :=
  /-| delete -/
  do
    let t' ← del x t fuel
    some (blacken t')
  /-|| miscolor_delete -/
  /-|
  del x t fuel
  -/
  /- |-/

def find (x : Int) : Tree → Option Int
  | E => none
  | T _ l y vy r =>
    if x < y then find x l
    else if y < x then find x r
    else some vy

def size : Tree → Nat
  | E => 0
  | T _ l _ _ r => 1 + size l + size r

end RBT.Impl
