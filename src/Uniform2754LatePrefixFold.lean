import Std

/-!
A forward fold for the prefix weights. States carry counts and the masks of
marked lanes within one block. The input rank oracle returns a numerator
over 2^48, as do the point rates. The accumulated state uses units of
2^-256. Each transition rounds up after including its thinning multiplicity.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

def ceilDiv (a d : Nat) := (a + d - 1) / d

def choose (n i : Nat) :=
  (List.range i).foldl (fun c v => c * (n-v) / (v+1)) 1

def unit : Nat := 2^48

def point (u t distance : Nat) (virgin : Bool) :=
  let d := 2^t
  let hits := if distance < u*d then (u*d+2048)/2049 - d/2049 else 0
  let first := ceilDiv (hits * unit) ((u-1)*d)
  let released := if distance = 2049 then unit/2048 else
    if distance = 1024 then unit/1024 else unit/512
  max first (if virgin || t < 9 then 0 else released)

structure Row where
  width : Nat
  lanes : Nat
  last : Nat

def Row.block (r : Row) := r.last / 4 * 4
def Row.start (r : Row) := r.block - (if r.last % 4 < 2 then 12 else 8)
def Row.grouped (r : Row) : Bool :=
  r.lanes >= 29 || (r.last == 32 && r.lanes == 28) || (r.last == 33 && r.lanes >= 27)

structure Marks where
  active : List Nat := []
  retired : List Nat := []
deriving DecidableEq, Repr, Ord

/-- Every subset occurs with its own multiplicity even when masks repeat. -/
def splitMarks : List Nat → List Marks
  | [] => [{}]
  | x :: xs =>
    (splitMarks xs).flatMap fun m =>
      [{m with active := x :: m.active}, {m with retired := x :: m.retired}]

inductive Check where
  | skip
  | old
  | join
  | leave
deriving DecidableEq, Repr

def Marks.update (m : Marks) (k bit : Nat) : Check → Marks
  | .skip => m
  | .old =>
    if k > 3 then m else
    {m with active := (m.active.map (· ||| bit)) ++ List.replicate (k - m.active.length) bit}
  | .join => {m with active := bit :: m.active}
  | .leave => {m with retired := bit :: m.retired}

def Marks.sort (m : Marks) : Marks :=
  ⟨m.active.mergeSort, m.retired.mergeSort⟩

structure State where
  center : Nat
  count : Nat
  pending : Bool := false
  flags : Nat := 0
  group : Nat := 0
  marks : Marks := {}
deriving DecidableEq, Repr, Ord

def State.busy (s : State) := s.center + 2*s.pending.toNat

def State.reset (s : State) (r : Row) (t : Nat) : State :=
  if t = r.start then
    {s with count := s.busy, group := if r.grouped then min 7 ((s.count-s.busy+1)/2) else 7}
  else s

def State.slots (s : State) (r : Row) (fresh : Bool) :=
  if fresh then r.lanes - s.count else s.count - s.busy

/-- Sum over available slots. At most twice the stored group index can
have pre-window releases, except for the overflow group. -/
def State.total (s : State) (r : Row) (t : Nat) (fresh : Bool)
    (date distance size : Nat) :=
  let stale := if s.group = 7 then r.lanes else 2*s.group
  let rate := point r.width date distance (fresh && t < r.start)
  if !fresh || size <= stale then size*rate
  else stale*rate + (size-stale)*point r.width date distance true

abbrev Price := Nat → Bool → List Nat → Nat
abbrev Layer := List (State × Nat)

def flag (r : Row) (t : Nat) := 2 ^ ((t + 12 - r.block)/4)
def rebate (r : Row) (t : Nat) (s : State) : Bool :=
  t + 8 >= r.last && (s.flags &&& flag r t) == 0

structure Move where
  center : Nat
  pending : Bool
  added : Nat
  extra : Bool
  check : Check
  weight : Nat
  shift : Nat
  fresh : Bool := true

def emit (price : Price) (r : Row) (t : Nat) (s : State) (m : Marks)
    (v : Move) : Layer :=
  if v.weight = 0 then [] else
  let flags := if t >= r.start && (v.extra || (t >= r.block && (s.center != 0 || v.fresh)))
    then s.flags ||| flag r t else s.flags
  let x := m.update s.center (2^(t%4)) v.check
  let close := t%4 == 3 || t == r.last
  let w := if close then
      ceilDiv (v.weight * price t (t == r.last) (x.active ++ x.retired)) (2^(v.shift+48))
    else ceilDiv v.weight (2^v.shift)
  let next : State := ⟨v.center,s.count + v.added,v.pending,flags,s.group,
    if close then {} else x.sort⟩
  [(next,w)]

/-- The two classes are recently observed inactive lanes and all others. -/
def activate (r : Row) (t : Nat) (s : State) (i next w : Nat) (a : Bool) : List Move :=
  let size := s.slots r a
  if size = 0 then [] else
  let age := if t < r.start then t else t - r.start
  let p := s.pending
  let d := s.center + 2
  let direct := if a || age >= 9 then
      let far := s.total r t a t 1024 size
      let near := s.total r t a t 2049 size
      [Move.mk next false a.toNat p .skip (w*(near+far)) (d+49) true,
       Move.mk next false a.toNat true .leave (w*far) (d+48+(rebate r t s && !p).toNat) true,
       Move.mk (next+1) false a.toNat p .join (w*near) (d+49) true]
    else []
  let pair := if i == s.center && (a || age >= 8) then
      let inner := s.total r t a (t+1) 1024 size
      [false,true].flatMap fun c =>
        let rest := s.slots r c - (a == c).toNat
        if (c || age >= 8) && rest > 0 then
          let outer := s.total r t c (t+1) 1023 rest
          [Move.mk next true (a.toNat+c.toNat) p .skip (w*inner*outer) (d+96) true]
        else []
    else []
  direct ++ pair

def moves (r : Row) (t : Nat) (s : State) (i base mode : Nat) : List Move :=
  let serves := s.pending && mode == 0
  let next := i + (mode == 2).toNat
  let factor := if s.pending then
      if serves then (if rebate r t s then 3 else 12) else (if rebate r t s then 1 else 3)
    else 4
  let w := base * factor
  let idle := if t == r.last || serves || s.center != 0 then
      let test := if t == r.last || (!serves && i == s.center) then Check.old else Check.skip
      [Move.mk next false 0 s.pending test w (s.center+2) false]
    else []
  if t == r.last then idle else
  idle ++ [false,true].flatMap (activate r t s i next w)

def edges (price : Price) (r : Row) (t : Nat) (entry : State × Nat) : Layer :=
  let s := entry.1.reset r t
  let anon := s.center - s.marks.active.length
  (splitMarks s.marks.active).flatMap fun split =>
    let m := { split with retired := split.retired ++ s.marks.retired }
    (List.range (anon+1)).flatMap fun a =>
      let i := a + m.active.length
      if t == r.last && i != s.center then [] else
      let base := entry.2 * choose anon a
      (List.range (if s.pending then 3 else 1)).flatMap fun mode =>
        (moves r t s i base mode).flatMap (emit price r t s m)

def combine (acc : Layer) (v : State × Nat) : Layer :=
  match acc with
  | [] => [v]
  | (s,w) :: rest =>
    if s = v.1 then (s,w+v.2) :: rest else v :: acc

def collect (l : Layer) : Layer :=
  (l.mergeSort (fun a b => compare a.1 b.1 != .gt)).foldl combine []

def initial (r : Row) : Layer :=
  (List.range (r.lanes+1)).map fun k =>
    (⟨k,k,false,0,0,{}⟩, ceilDiv (2^256 * choose r.lanes k *
      (r.width-1)^(r.lanes-k)) (r.width^r.lanes))

def layers (price : Price) (r : Row) : Nat → Layer
  | 0 => initial r
  | t+1 => collect ((layers price r t).flatMap (edges price r t))

def compatible (r : Row) (s : State) (recent high mid : Nat) : Bool :=
  let x := (s.flags.testBit 3 || s.center != 0).toNat
  let y := (s.flags.testBit 2).toNat
  let z := (s.flags.testBit 1).toNat
  let lo := x+y+(if r.last == r.block then z else 0)
  let hi := x+y+z
  let extra := (r.last%4 == 0 && s.flags.testBit 0).toNat
  recent == s.count && min recent lo <= high && high <= min recent hi &&
    mid <= min extra (recent-high)

def numerator (price : Price) (r : Row) (recent high mid : Nat) : Nat :=
  (layers price r (r.last+1)).foldl (fun acc v =>
    if compatible r v.1 recent high mid then acc+v.2 else acc) 0

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
