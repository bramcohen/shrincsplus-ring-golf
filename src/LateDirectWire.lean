import LateDirectJumpRun
import LateDirectBankRows

namespace Uniform2754.LateProduct.Fast.Bank.Run

structure Directory where
  size : Nat
  modulus : Nat
  first : Nat
  second : Nat
  offsets : Nat → Nat
  ranks : Nat → Nat
  keys : Nat → Nat

def Directory.rank (D : Directory) (b a : Nat) (w : State) :=
  let z := if a < 3 then (w.z+3)/4 else w.z
  let family := if b = 1 then 1 else if b = 2 ∧ a = 3 then 2 else 0
  let tags := w.tx/2 + 2*(w.ty/2) + 4*(w.tz/2)
  arg (2*a + 8*w.k + 256*w.x + 8192*w.y + 262144*z + 8388608*tags + family*2^26) fun q =>
    let g := (q*D.first % 2147483647) % D.modulus
    get D.ranks 14 (((q*D.second % 2147483647) + get D.offsets 14 g) % D.size)

def Directory.row (D : Directory) (n j : Nat) :=
  arg (get D.keys 28 j) fun q =>
  let part := fun (s m : Nat) => (q >>> s) &&& m
  let a := part 1 3
  let k := part 3 31
  let x := part 8 31
  let y := part 13 31
  let z := part 18 31
  let w : State := ⟨k,x,y,if a < 3 then min (4*z) (n-k-x-y) else z,
    2*part 23 1, 2*part 24 1, 2*part 25 1⟩
  (a,w)

structure Frame where
  head : Nat
  body : Nat → Nat
  pools : Nat → Nat

def Frame.field (D : Frame) (g p : Nat) := (D.head >>> (36*g+12*p)) &&& 4095

private def computedCodeBit : Nat := 36 * 29

/-- Read the same code fields from a formula on one lane at a time. -/
def Frame.computed (head : Nat) (fine : Nat → Nat → Bool → Nat)
    (pool : Nat → Bool → Nat) : Frame :=
  ⟨head ||| (2 ^ computedCodeBit),
    fun j => fine (j / 8192) (j / 2 % 4096) (j % 2 == 1),
    fun j => pool (j / 2) (j % 2 == 1)⟩

def Frame.half (D : Frame) (n g r : Nat) (i : Bool) : Option Nat :=
  let code := if D.head.testBit computedCodeBit then D.body (8192*g + 2*r + i.toNat)
    else arg (get D.body 38 (D.field g 2 + r)) fun bits =>
      (bits >>> (19*i.toNat)) &&& (2^19-1)
  arg code fun d => if d = 0 then none else some (unit n * decode d)

def Frame.pooled (D : Frame) (n : Nat) (i : Bool) (k : Nat) : Option Nat :=
  let j := 2*k+i.toNat
  let code := if D.head.testBit computedCodeBit then D.pools j else get D.pools 19 j
  arg code fun d => if k ≤ n ∧ d ≠ 0 then some (unit n * decode d) else none

def Frame.access (D : Frame) (K : Directory) (n b : Nat) (i : Bool) (a : Nat) (w : State) :=
  arg (if a = 1 then w.x else 11+w.x) fun g =>
  arg (K.rank b a w) fun j =>
  if g < 29 ∧ D.field g 0 ≤ j ∧ j-D.field g 0 < D.field g 1 ∧ K.row n j = (a,w)
  then D.half n g (j-D.field g 0) i else none

def lift (n b a : Nat) (w : State) :=
  let warm := fun x t => if x = 0 then t else max 2 t
  let limit := if n ≤ 10 then 5 else if n ≤ 13 then 6 else 7
  if b = 0 ∨ w.k+w.x+w.y+w.z < limit then w else
    {w with z := if a = 2 ∧ b ≤ 7 then n-w.k-w.x-w.y else w.z
            tx := warm w.x w.tx
            ty := warm w.y w.ty
            tz := if a = 3 then warm w.z w.tz else w.tz}

def fill (D : Frame) (K : Directory) (n b : Nat) (X : Values) : Values where
  fine i a w :=
    let v := lift n b a w
    (D.access K n b i a v).getD (X.fine i a v)
  pool i k := (D.pooled n i k).getD (X.pool i k)

def threshold (u b n C : Nat) :=
  if b = 10 then C else roundUp n (upward C (scale u b n))

def shared (u b : Nat) := if 2 ≤ b then 16 else u

structure Tape where
  marker : Nat
  directory : Directory
  slots : Nat → Frame
  bill : Nat → Values

def Tape.full (T : Tape) (n b : Nat) : Values :=
  fill (T.slots b) T.directory n b ⟨fun _ _ _ => T.marker,fun _ _ => T.marker⟩

def Tape.short (T : Tape) (P : Prices) (u n b : Nat) : Values :=
  fill (T.slots b) T.directory n b
    (step P (shared u b) b n T.marker (T.bill b) (T.full n (b+1)))

def Tape.bound (T : Tape) (u n b : Nat) := threshold (shared u b) b n T.marker

def test (P : Prices) (u b n C : Nat) (I X : Values) (i : Bool) (a : Nat) (w : State) (v : Nat) :=
  let z := raw P u b n C X i a w
  decide (b = 10 ∨ z < C) && decide (charge u b n (I.fine i a w) z ≤ v)

def testPool (P : Prices) (u b n C : Nat) (I X : Values) (i : Bool) (k v : Nat) :=
  let z := tail P.pool u b n X i k 0
  decide (b = 10 ∨ z < C) && decide (charge u b n (I.pool i k) z ≤ v)

def compare (v : Option Nat) (p : Nat → Bool) : Bool :=
  match v with
  | none => true
  | some x => p x

def check (D : Frame) (K : Directory) (P : Prices) (u b n C : Nat) (I X : Values) (g r : Nat) :=
  let x := K.row n (D.field g 0 + r)
  let p := fun i => compare (D.half n g r i) (test P u b n C I X i x.1 x.2)
  p false && p true

def group (D : Frame) (K : Directory) (P : Prices) (u b n C : Nat) (I X : Values) (g : Nat) :=
  every (check D K P u b n C I X g) (D.field g 1)

def pools (D : Frame) (P : Prices) (u b n C : Nat) (I X : Values) :=
  every (fun k =>
    let p := fun i => compare (D.pooled n i k) (testPool P u b n C I X i k)
    p false && p true) (n+1)

end Uniform2754.LateProduct.Fast.Bank.Run
