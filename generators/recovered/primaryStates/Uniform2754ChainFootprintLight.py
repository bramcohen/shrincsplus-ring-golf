"""Emit the q7 u16 opening in an isolated arithmetic environment.

Run with a new scratch directory as the sole argument. Compile LightBase,
LightData and LightOpen there, in that order. LightData includes literal
decks and cache numerals derived from the supplied rate banks. Its data
namespace can also be reused with production imports for a timing probe.
Only use these modules to measure numerical reductions. The exported
rate tables still need their original correctness proofs for a submission.
"""
import lzma
import math
import sys
from pathlib import Path

BASE = r"""import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Eval
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
namespace Alias29.PairLite
abbrev Gain := Bool → Nat → Nat → Nat

def flat (G : Gain) (j : Nat) := G (decide (j%2=1)) ((j%6)/2) (j/6)

end Alias29.PairLite
namespace Short2755.Primary.RootGame.Alias29
namespace Paths
def radix (b : ℕ) := if b < 2 then 255 else if b < 8 then 1445 else 2025

end Paths
open Paths
namespace Reentry
def num (u b : ℕ) := if b=0 then 0 else if b ≤ 2 then u else
  if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1
def den (u b : ℕ) := if b ≤ 2 then 4096*(u-1) else
  if b=3 then 8192*(u-1) else if b=4 then 131072*(u-1) else 4096

namespace Paired
structure Window where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  tx : ℕ
  ty : ℕ
  tz : ℕ
deriving DecidableEq, Repr

def budget (t : ℕ) := if t=0 then 1 else if t=1 then 2 else 4

def origin (k : ℕ) : Window := ⟨k,0,0,0,0,0,0⟩

namespace Forest.Single.Prefix.Mixed
def move (w : Window) (n a i t : ℕ) : Window :=
  let rem := min w.y (n-w.x-a)
  ⟨i,a-i,w.x,rem,t,w.tx,if rem=0 then 0 else w.ty⟩

def denominator (b r : ℕ) := 4*(16*radix b)^(r+1)

namespace Badges
def raise (t : ℕ) := if t=0 then 0 else 2
def boost (w : Window) : Window :=
  {w with tx := raise w.tx,ty := raise w.ty,tz := raise w.tz}

end Badges
namespace Packed
abbrev Pair := Bool → ℕ
def old (u b : ℕ) : Pair := fun _ => num u b
def band (D a v : ℕ) : Pair := fun j =>
  (if j then if a=3 then 1 else v else if a=2 ∧ v≠4 then 0 else v) * (D/2048)
def cohort (D a t cnt : ℕ) : List Pair :=
  match cnt with
  | 0 => []
  | n+1 => band D a (budget t) :: List.replicate n (band D a 1)
def detail (u b n : ℕ) (w : Window) :=
  cohort (den u b) 2 w.ty w.y ++ (cohort (den u b) 3 w.tz w.z ++
    List.replicate (n-w.k-w.x-w.y-w.z) (old u b))
def pool (u b n k r : ℕ) :=
  List.replicate (min 2 r) (band (den u b) 0 4) ++
    (List.replicate (r-min 2 r) (band (den u b) 0 1) ++ List.replicate (n-k-r) (old u b))

def value (L : List (Bool → ℕ)) (E T : ℕ) :=
  (L.map (fun r => 1+r false*E+r true*T)).prod
def base (L : List (Bool → ℕ)) := value L 1 1 + 1
def packed (L : List (Bool → ℕ)) (q : ℕ) := value L (base L) (base L ^ (q+1))

def upward (x d : ℕ) := (x+(d-1))/d

def scale (u b n s : ℕ) := (den u b)^n * (denominator b n*s)

end Packed
namespace Kernel
abbrev Deck := ℕ → ℕ → Bool → Bool → ℕ → ℕ × ℕ
abbrev Gain := Bool → ℕ → ℕ → ℕ
def atCell (A : Deck) (n k e l : ℕ) (i o : Bool) (a s : ℕ) :=
  let (R,Z) := A e l i o a
  ((Z / (R^(n+1))^k) % R^(n+1)) / R^s % R

abbrev Switches := ℕ → Bool → Window → ℕ

def slot (q d e : ℕ) := e+(q+1)*(d-e)

namespace Sparse
abbrev Cell := Option ℕ

def Sound (x : Cell) (y : ℕ) := ∀ t, x = some t → y = t

def add (a b : Cell) : Cell := do
  let x ← a
  let y ← b
  return x+y

def times (a : ℕ) (b : Cell) : Cell :=
  if a=0 then some 0 else b.map (a*·)

def series (f : ℕ → Cell) : ℕ → Cell
  | 0 => some 0
  | n+1 => add (series f n) (f n)

abbrev Slots := Bool → ℕ → ℕ → Cell
def cellAt (S : Slots) (j : ℕ) := S (decide (j%2=1)) ((j%6)/2) (j/6)

def contract (A : Deck) (N k e l : ℕ) (i : Bool) (S : Slots) :=
  series (fun j => times (_root_.Alias29.PairLite.flat (atCell A N k e l i) j)
    (cellAt S j)) ((k+(e+l)+1)*6)

section
variable (u b n k : ℕ) (L : List Packed.Pair)

def row (H : ℕ → ℕ → Cell) (d : ℕ) :=
  let R := Packed.base L
  let Z := Packed.packed L n
  times (den u b ^ (n-d)) (series (fun e =>
    times ((Z/R^slot n d e)%R)
      (times ((16*radix b)^(n-(k+e+(d-e)))) (H e (d-e)))) (d+1))

def segment (cut stop : ℕ) (H : ℕ → ℕ → Cell) :=
  let start := min (n+1) cut
  series (fun j => row u b n k L H (start+j)) (min (n+1) stop-start)

end
structure PartialPage where
  kept : Bool → Window → Cell
  other : Bool → ℕ → ℕ → Cell

def raisePage (P : PartialPage) : PartialPage :=
  {P with kept := fun i w => P.kept i (Badges.boost w)}

section
variable (u b n N : ℕ) (A : Deck) (P : PartialPage)

def detailCost (w : Window) (i : Bool) (cut : ℕ) :=
  segment u b n w.k (Packed.detail u b n w) 0 cut (fun e l =>
    contract A N w.k e l i (fun o a s => P.kept o (move w n (w.k+(e+l)) s a)))

def poolCost (k r : ℕ) (i : Bool) (cut : ℕ) :=
  segment u b n k (Packed.pool u b n k r) (min (n+1) cut) (n+1) (fun e l =>
    contract A N k e l i (fun o _ s => P.other o s (min (n-s) (r+(k+(e+l)-s)))))

end
def raiseValue (D : ℕ) (v : Cell) := v.map (fun z => Packed.upward z D)

def plus (A B : PartialPage) : PartialPage where
  kept i w := add (A.kept i w) (B.kept i w)
  other i k r := add (A.other i k r) (B.other i k r)

def pad (P : PartialPage) (v : ℕ) : PartialPage where
  kept i w := add (P.kept i w) (some v)
  other i k r := add (P.other i k r) (some v)

def opening (u n : ℕ) (P : PartialPage) :=
  series (fun k => times (n.choose k) (times ((u-1)^(n-k))
    ((raisePage P).kept false (origin k)))) (n+1)

namespace Higher
variable (u b n N : ℕ) (A : Deck) (C : Switches) (P : PartialPage)

def advance : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1)
      (add (detailCost u b n N A P w i (C b i w)) (poolCost u b n N A P w.k (w.x+w.y+w.z) i (C b i w)))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (poolCost u b n N A P k r i 0) else none

end Higher
namespace Index
structure Page where
  len : ℕ
  keyBits : ℕ
  valueBits : ℕ
  keys : ℕ
  values : ℕ

def digit (bits z j : ℕ) := (z >>> (j*bits)) % (1 <<< bits)
def Page.key (t : Page) (j : ℕ) := digit t.keyBits t.keys j
def Page.atRow (t : Page) (j : ℕ) := digit t.valueBits t.values j

def locate (t : Page) (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | f+1,lo,hi =>
    let mid := (lo+hi)/2
    if hi≤lo then lo else
    if t.key mid < x then locate t x f (mid+1) hi else locate t x f lo mid

def query {α : Type} [DecidableEq α] (t : Page) (decode : ℕ → α)
    (addr : α → ℕ) (a : α) : Cell :=
  let j := locate t (addr a) (t.len.log2 + 1) 0 t.len
  if j < t.len ∧ decode (t.key j) = a then some (t.atRow j) else none

def Valid {α : Type} (t : Page) (decode : ℕ → α) (f : α → Cell) :=
  ∀ j < t.len, f (decode (t.key j)) = some (t.atRow j)
instance {α : Type} (t : Page) (decode : ℕ → α) (f : α → Cell) :
    Decidable (Valid t decode f) := by unfold Valid;infer_instance

abbrev Key := Bool × Window
abbrev Other := Bool × ℕ × ℕ
def point (v : ℕ) : Key :=
  let r := v/2
  (decide (v%2=1),⟨r%32,r/32%32,r/1024%32,r/32768%32,r/1048576%3,r/3145728%3,r/9437184%3⟩)
def rank (a : Key) : ℕ :=
  let w := a.2
  a.1.toNat + 2*(w.k+32*(w.x+32*(w.y+32*(w.z+32*(w.tx+3*(w.ty+3*w.tz))))))
def pair (v : ℕ) : Other := (decide (v%2=1),v/2%32,v/64)
def pairRank (a : Other) : ℕ := a.1.toNat + 2*(a.2.1+32*a.2.2)

structure Block where
  fine : Page
  pool : Page
def readRows (b : Block) : PartialPage :=
  ⟨fun i w => query b.fine point rank (i,w),fun i k r => query b.pool pair pairRank (i,k,r)⟩

def Accepted (b : Block) (P : PartialPage) :=
  Valid b.fine point (fun a => P.kept a.1 a.2) ∧
  Valid b.pool pair (fun a => P.other a.1 a.2.1 a.2.2)
instance (b : Block) (P : PartialPage) : Decidable (Accepted b P) := by
  unfold Accepted;infer_instance

variable (u n N : ℕ) (b : Fin 11) (bits : ℕ) (A B : ℕ → Deck) (C : Switches)
abbrev Cache := ℕ → Block

def loadStep (F : Cache) (j : ℕ) := readRows (F j)
def cached (F : Cache) (P : PartialPage) (d : ℕ) :=
  if d=0 then P else loadStep F (b.val-d)

def ticket (F : Cache) (P : PartialPage) (v j : ℕ) :=
  decide (Accepted (F j) (pad (Higher.advance u j n N (A j) C (raisePage P)) v))

def audit (F : Cache) (P : PartialPage) (v : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => audit F P v d &&
      ticket u n N A C F (if d=0 then P else loadStep F (b.val-d)) v (b.val-(d+1))

def atOffset (b : Block) (P : PartialPage) (j : ℕ) :=
  if j < b.fine.len then
    let a := point (b.fine.key j)
    P.kept a.1 a.2 == some (b.fine.atRow j)
  else
    let i := j-b.fine.len
    let a := pair (b.pool.key i)
    P.other a.1 a.2.1 a.2.2 == some (b.pool.atRow i)
def rangeOK (b : Block) (P : PartialPage) (j d : ℕ) :=
  decide (∀ t < d, atOffset b P (j+t) = true)

end Index
end Sparse
end Kernel
end Forest.Single.Prefix.Mixed
end Paired
end Reentry
end Short2755.Primary.RootGame.Alias29
end

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Roll

def put (n : ℕ) (f : ℕ → Cell) : Cell :=
  match n with
  | 0 => f 0
  | j+1 => f (j+1)

def flag (v : Bool) (f : Bool → Cell) : Cell := if v then f true else f false

def remember (P : PartialPage) : PartialPage where
  kept i w := flag i fun i =>
    put w.k fun k => put w.x fun x => put w.y fun y => put w.z fun z =>
    put w.tx fun a => put w.ty fun b => put w.tz fun c =>
    P.kept i ⟨k,x,y,z,a,b,c⟩
  other i k r := flag i fun i => put k fun k => put r fun r => P.other i k r

def fuse (a : Cell) (v : ℕ) (b : Cell) : Cell :=
  match a, b with
  | some p, some q => some (p+v*q)
  | _, _ => none

def evalTerms (F : ℕ → ℕ) (W : ℕ → Cell) : ℕ → Cell
  | 0 => some 0
  | j+1 =>
    if F j = 0 then evalTerms F W j else fuse (evalTerms F W j) (F j) (W j)

end Roll

namespace Blend
open Roll

def coeff (L : List Packed.Pair) (d : ℕ) :=
  let R := Packed.base L
  (Packed.value L R 0 / R^d) % R

def rowSum (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rowSum F j + F j

def three (G : Gain) (o : Bool) (s : ℕ) := G o 0 s + G o 1 s + G o 2 s

def combine (A : Deck) (N k d : ℕ) (i o : Bool) (s : ℕ) :=
  rowSum (fun e =>
    d.choose e * three (atCell A N k e (d-e) i) o s) (d+1)

def weight (u b n k : ℕ) (L : List Packed.Pair) (d : ℕ) :=
  coeff L d * (den u b ^ (n-d) * (16*Paths.radix b)^(n-(k+d)))

end Blend

namespace Lanes
open Roll

def stack (w m : ℕ) (X : ℕ → Cell) :=
  series (fun j => times ((1 <<< (w*j)) + (1 <<< (w*m))) (X j)) m

abbrev Ops := List (ℕ × Bool × ℕ)

def push (v : ℕ) (o : Bool) (s : ℕ) (xs : Ops) :=
  if v = 0 then xs else (v,o,s)::xs

def pairs (G : Bool → ℕ → ℕ) : ℕ → Ops
  | 0 => []
  | s+1 => push (G true s) true s (push (G false s) false s (pairs G s))

def dot (S : Bool → ℕ → Cell) : Ops → Cell
  | [] => some 0
  | (v,o,s)::xs => fuse (dot S xs) v (S o s)

def width (n : ℕ) := 72*n+128

def pack (n : ℕ) (P : PartialPage) (o : Bool) (s : ℕ) :=
  flag o fun o => put s fun s =>
    stack (width n) (n+1) (fun j => P.other o s (j-s))

def basic (n r m : ℕ) (P : PartialPage) (o : Bool) (s : ℕ) :=
  P.other o s (min (n-s) (r+(m-s)))

end Lanes

namespace Shape
open Roll

abbrev Rules := List (ℕ × Bool × ℕ × ℕ)

def push (v : ℕ) (o : Bool) (a s : ℕ) (xs : Rules) :=
  if v = 0 then xs else (v,o,a,s)::xs

def rules (G : Gain) : ℕ → Rules
  | 0 => []
  | s+1 => push (G true 1 s + G true 2 s) true 2 s
    (push (G false 1 s + G false 2 s) false 2 s
    (push (G true 0 s) true 0 s
    (push (G false 0 s) false 0 s (rules G s))))

def dot (S : Slots) : Rules → Cell
  | [] => some 0
  | (v,o,a,s)::xs => fuse (dot S xs) v (S o a s)

def common (A : Deck) (N k e l : ℕ) (i : Bool) (S : Slots) :=
  put k fun k => put e fun e => put l fun l => flag i fun i =>
    dot S (rules (atCell A N k e l i) (k+(e+l)+1))

def coeff (n : ℕ) (L : List Packed.Pair) (d e : ℕ) :=
  (Packed.packed L n / Packed.base L ^ slot n d e) % Packed.base L

def factor (u b n k d : ℕ) :=
  den u b ^ (n-d) * ((16*Paths.radix b)^(n-(k+d)))

def small (u b n k : ℕ) (L : List Packed.Pair) (stop : ℕ) (H : ℕ → ℕ → Cell) :=
  series (fun d => times (factor u b n k d) (evalTerms (coeff n L d)
    (fun e => H e (d-e)) (d+1))) stop

section
variable (u b n N : ℕ) (A : Deck) (P : PartialPage)

def fine (w : Window) (i : Bool) (cut : ℕ) :=
  put w.k fun k => put w.y fun y => put w.z fun z =>
  put w.ty fun ty => put w.tz fun tz => put (n-k-w.x-y-z) fun old =>
  let L := Packed.cohort (den u b) 2 ty y ++ (Packed.cohort (den u b) 3 tz z ++
    List.replicate old (Packed.old u b))
  small u b n k L (min cut (n-k-w.x+1)) (fun e l =>
    put (k+(e+l)) fun m =>
    put w.x fun x => put (min w.y (n-x-m)) fun y =>
    put (Badges.raise w.tx) fun tx => put (Badges.raise (if y=0 then 0 else w.ty)) fun ty =>
      common A N k e l i (fun o a s => P.kept o ⟨s,m-s,x,y,a,tx,ty⟩))

end

def normal (P : PartialPage) : PartialPage where
  kept := P.kept
  other := (remember P).other

end Shape

namespace Port
open Roll

abbrev Coefficients := ℕ → ℕ → ℕ

abbrev Cache := ℕ → Bool → Bool → Option Coefficients

def empty : Cache := fun _ _ _ => none

def fields (N width code : ℕ) : Coefficients :=
  fun k s => Index.digit width code (k*(N+1)+s)

def value (A : Deck) (B : Cache) (N k d : ℕ) (i o : Bool) (s : ℕ) :=
  if k+d ≤ N then
    match B d i o with
    | some g => g k s
    | none => Blend.combine A N k d i o s
  else Blend.combine A N k d i o s

def slice (A : Deck) (B : Cache) (N k d : ℕ) (i : Bool) (S : Bool → ℕ → Cell) :=
  Lanes.dot S (Lanes.pairs (value A B N k d i) (k+d+1))

def diagonal (A : Deck) (B : Cache) (N n k d : ℕ) (i : Bool) (P : PartialPage) (r : ℕ) :=
  let fallback := fun _ : Unit => slice A B N k d i (Lanes.basic n r (k+d) P)
  match slice A B N k d i (Lanes.pack n P) with
  | none => fallback ()
  | some z =>
    if z < (1 <<< (Lanes.width n*(n+2))) then
      some (Index.digit (Lanes.width n) z (min n (r+(k+d))))
    else fallback ()

def pool (u b n N : ℕ) (A : Deck) (B : Cache) (P : PartialPage) (k r : ℕ) (i : Bool) (cut : ℕ) :=
  put k fun k => put r fun r => put cut fun cut =>
  let L := Packed.pool u b n k r
  let start := min (n+1) cut
  evalTerms (fun j => Blend.weight u b n k L (start+j))
    (fun j => put (start+j) fun d => flag i fun i =>
      diagonal A B N n k d i P r)
    (n-k+1-start)

def quick (u b n N : ℕ) (A : Deck) (B : Cache) (P : PartialPage) (w : Window) (i : Bool) (cut : ℕ) :=
  put cut fun c =>
    if c = 0 then pool u b n N A B P w.k (w.x+w.y+w.z) i 0
    else if n-w.k < c then Shape.fine u b n N A P w i c
    else add (Shape.fine u b n N A P w i c) (pool u b n N A B P w.k (w.x+w.y+w.z) i c)

def shared (u b n N : ℕ) (A : Deck) (B : Cache) (C : Switches) (P : PartialPage) : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1) (quick u b n N A B P w i (C b i w))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (pool u b n N A B P k r i 0) else none

def stage (u n N v b : ℕ) (A : Deck) (B : Cache) (C : Switches) (P : PartialPage) :=
  Shape.normal (pad (shared u b n N A B C P) v)

def seven (u n N : ℕ) (A : ℕ → Deck) (B : ℕ → Cache) (C : Switches) (v : ℕ) (P : PartialPage) :=
  let p₇ := remember P
  let p₆ := stage u n N v 6 (A 4) (B 4) C p₇
  let p₅ := stage u n N v 5 (A 4) (B 4) C p₆
  let p₄ := stage u n N v 4 (A 4) (B 4) C p₅
  let p₃ := stage u n N v 3 (A 4) (B 4) C p₄
  let p₂ := stage u n N v 2 (A 4) (B 4) C p₃
  let p₁ := stage u n N v 1 (A 1) (B 1) C p₂
  stage u n N v 0 (A 0) (B 0) C p₁

end Port

namespace Index.Route

def span (n : ℕ) := (n+1)*(n+2)*(n+3)*(n+4)/24

def position (n : ℕ) (i : Bool) (w : Window) :=
  let a := w.k+w.x
  let b := a+w.y
  let c := b+w.z
  let rank := w.k + a*(a+1)/2 + b*(b+1)*(b+2)/6 + c*(c+1)*(c+2)*(c+3)/24
  i.toNat + 2*(rank + span n * (w.tx/2+w.ty+2*w.tz))

def okTag (x : ℕ) := x == 0 || x == 2

def read (n bits z : ℕ) (i : Bool) (w : Window) : ℕ :=
  if z = 0 then 0
  else if w.k+w.x+w.y+w.z ≤ n && okTag w.tx && okTag w.ty && okTag w.tz then
    digit bits z (position n i w)
  else 0

end Index.Route

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
"""

PREFIX = "Uniform2754ChainFootprint"
NS = "Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Tail7U16"
HEADER = f"""namespace {NS}.Light
noncomputable section
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false
set_option linter.unusedVariables false
"""
FOOTER = f"end\nend {NS}.Light\n"
OPTIONS = ("false", "true")


def load(root, b):
    data = {}
    path = root / f"Uniform2753Rates28b{b}.xz"
    with lzma.open(path, "rb") as fp:
        for row in fp:
            a = row.split()
            k, e, l = map(int, a[2:5])
            if k > 7:
                break
            if k + e + l > 7:
                continue
            i, o, t = map(int, a[5:8])
            vals = list(map(int, a[8:]))
            assert len(vals) == k + e + l + 1
            assert int(a[0]) == b and int(a[1]) == (1445 if b == 4 else 255)
            data[k, e, l, i, o, t] = vals
    assert len(data) == math.comb(10, 3) * 12
    return data


def chamber(data, name):
    lines = [f"namespace {name}"]
    deck = ["def A : Deck := fun e l i o t =>"]
    cache = ["def B : Port.Cache := fun d i o =>"]
    for d in range(8):
        for e in range(d+1):
            l = d - e
            row = f"r{e}x{l}"
            deck.append(f"  if e={e} ∧ l={l} then {row} i o t else")
            lines.append(f"def {row} (i o : Bool) (t : ℕ) : ℕ × ℕ :=")
            for i, x in enumerate(OPTIONS):
                for o, y in enumerate(OPTIONS):
                    for t in range(3):
                        cells = [(8*k+s, v) for k in range(8-d)
                                 for s, v in enumerate(data[k,e,l,i,o,t]) if v]
                        if not cells:
                            continue
                        r = 1 + sum(v for _, v in cells)
                        z = sum(v*r**j for j, v in cells)
                        assert all(z//(r**j)%r == v for j, v in cells)
                        lines.append(f"  if i={x} ∧ o={y} ∧ t={t} then ({r:#x},{z:#x}) else")
            lines.append("  (1,0)")
        for i, x in enumerate(OPTIONS):
            for o, y in enumerate(OPTIONS):
                z = 0
                for k in range(8-d):
                    for s in range(k+d+1):
                        v = sum(math.comb(d,e)*data[k,e,d-e,i,o,t][s]
                                for e in range(d+1) for t in range(3))
                        assert 0 <= v < 2**192
                        z += v << (192*(8*k+s))
                cache.append(f"  if d={d} ∧ i={x} ∧ o={y} then some (Port.fields 7 192 {z:#x}) else")
    return "\n".join(lines + deck + ["  (1,0)"] + cache + ["  none", f"end {name}", ""])


ROUTE = """
def decks (b : ℕ) : Deck :=
  if b=0 then First.A else if b=1 then Second.A else Middle.A
def banks (b : ℕ) : Port.Cache :=
  if b=0 then First.B else if b=1 then Second.B else Middle.B
"""

TEST = """
def initial := Port.seven 16 7 7 decks banks C 12 (readRows V7)
def expected : ℕ := 0x74ab8effb8368a036a262a0579dee8115087c2d8310ca86a31ccf7601a805684
theorem hit : opening 16 7 initial = some expected := by decide +kernel
#print axioms hit
"""


def generate(root, out):
    def body(stem):
        text = (root / (PREFIX + stem + ".lean")).read_text(encoding="utf-8")
        first, rest = text.split("\n", 1)
        assert first.startswith("import ")
        return rest

    base = BASE + "\n" + body("TailSwitch")
    data = "import LightBase\n" + body("Tail7U16C") + body("Tail7U16Pilot")
    data += HEADER
    for b, name in [(0, "First"), (1, "Second"), (4, "Middle")]:
        data += chamber(load(root, b), name)
    data += ROUTE + FOOTER
    result = "import LightData\n" + HEADER + TEST + FOOTER
    out.mkdir(exist_ok=True, parents=True)
    for name, text in [("LightBase", base), ("LightData", data), ("LightOpen", result)]:
        p = out / (name + ".lean")
        raw = text.encode("utf-8")
        if p.exists():
            if p.read_bytes() != raw:
                raise FileExistsError(p)
        else:
            p.write_bytes(raw)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Specify a scratch directory for the three Lean modules.")
    generate(Path(__file__).resolve().parent, Path(sys.argv[1]))
