import Mathlib.Tactic.Eval
import Uniform2752RetainedFeeWord
import Uniform2752RetainedDated
import Uniform2752RankFlag
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic

/-! RetainedCompact2752. RetainedDelta2752 checks both directions
in each supported case. The law and rounding proofs are in RetainedRankPacking. -/
open Finset
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 24000000
set_option Elab.async false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.UnionLaw.Certified
def cached (c h : ℕ) : ℕ :=
  if c = 0 then (if h = 0 then 0 else if h = 1 then 0 else if h = 2 then 37114784 else if h = 3 then 4209666811824 else if h = 4 then 74020914810300032 else 0) else
  if c = 1 then (if h = 0 then 2320 else if h = 1 then 141335108 else if h = 2 then 2333184107268 else if h = 3 then 25941706890394892 else if h = 4 then 237525252695988867924 else 0) else
  if c = 2 then (if h = 0 then 78740632 else if h = 1 then 811814456340 else if h = 2 then 7106407847173684 else if h = 3 then 56495466057472337532 else if h = 4 then 421894532472001667510980 else 0) else
  if c = 3 then (if h = 0 then 215389451032 else if h = 1 then 1646009310146444 else if h = 2 then 12022966364305697052 else if h = 3 then 84847606515483360614420 else if h = 4 then 583297127203149798181089516 else 0) else
  if c = 4 then (if h = 0 then 341024534783368 else if h = 1 then 2377281550014175908 else if h = 2 then 16216574613931942739428 else if h = 3 then 108699689589302332915836684 else if h = 4 then 718427624832092208786007726708 else 0) else
  if c = 5 then (if h = 0 then 450011273489368600 else if h = 1 then 3002322907384366283468 else if h = 2 then 19779610006311811776780828 else if h = 3 then 128959331855023496786835654932 else if h = 4 then 833592143086378842579295039094124 else 0) else
  if c = 6 then (if h = 0 then 544196622107750743912 else if h = 1 then 3540508933707669442854660 else if h = 2 then 22850271411707971420637822404 else if h = 3 then 146485293729765125830528579925292 else if h = 4 then 933774325266777197678683572715997140 else 0) else
  if c = 7 then (if h = 0 then 626191398489479041131832 else if h = 1 then 4009828529714300166892095404 else if h = 2 then 25538910929933988732509328881532 else if h = 3 then 161916001362961364380754165435796020 else if h = 4 then 1022546977617479253710394062100461515596 else 0) else
  if c = 8 then (if h = 0 then 698400424565142426396796168 else if h = 1 then 4424968886293330156119848464548 else if h = 2 then 27930528450259919067241473806297188 else if h = 3 then 175728538786828149638700603399675407244 else if h = 4 then 1102538892724218297020485440013199061552628 else 0) else
  if c = 9 then (if h = 0 then 762856744689881210030573849560 else if h = 1 then 4797654122230261866599016518998028 else if h = 2 then 30090900851988686904833717519296950108 else if h = 3 then 188285837317389431316424109942175133509332 else if h = 4 then 1175731953314870738664607145690459116275667884 else 0) else
  if c = 10 then (if h = 0 then 821215111569026505869654083431592 else if h = 1 then 5137141077242650565430603190266752580 else if h = 2 then 32071063702653743360299408565924559217924 else if h = 3 then 199866737874825025191964282578559155396150252 else if h = 4 then 1243641167850861530363685215022595407362494906900 else 0) else
  if c = 11 then (if h = 0 then 874793755796611865336585634836000632 else if h = 1 then 5450685038249380667585651749919562227564 else if h = 2 then 33910644362115666865966324881496904686782012 else if h = 3 then 210686675464237890109335131355533237266606639220 else if h = 4 then 1307434631494388106566658533865979199240575586897676 else 0) else
  if c = 12 then (if h = 0 then 924630745386935405721846368513597898568 else if h = 1 then 5743952884267315920640871770601427702274788 else if h = 2 then 35640463232670598226497095518118699369137322148 else if h = 3 then 220912934787024299078911776836138729327270272003404 else if h = 4 then 1368019557080543648308299429252988282416409188366295348 else 0) else
  0

def den (c : ℕ) := 1020^(c+5) * 24 * 2048^4

def term (c r h : ℕ) :=
  cached c h * r^h * (1020*2048)^(4-h) * (24 / h.factorial)

def numerator (c r : ℕ) :=
  min (den c) (term c r 0 + (term c r 1 + (term c r 2 + (term c r 3 + term c r 4))))

def terminal (u c r : ℕ) :=
  (numerator c r * 2^200 + u * (den c - 1)) / den c

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.UnionLaw.Certified
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
def series (n B : ℕ) (p : ℕ → ℕ) := ∑ i ∈ range n, p i * B^i

def decode (i : ℕ) : Finset (Fin 4) :=
  (if i%2 = 1 then {0} else ∅) ∪ (if i/2%2 = 1 then {1} else ∅) ∪
    (if i/4%2 = 1 then {2} else ∅) ∪ (if i/8%2 = 1 then {3} else ∅)

def groupAt (w codes h : ℕ) :=
  let stride := 16*(w+1)+9
  (codes >>> (stride*h)) &&& (2^stride-1)

def payload (w group : ℕ) := group &&& (2^(16*(w+1))-1)

def width (c m : ℕ) := max 8 (62-3*c-2*m) + 8

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves0 : List Nat := eval% (List.range 34).map (Uniform2752RankFlag.table 0 none)
def t0 (i : Nat) := leaves0.getD (min i 33) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves1 : List Nat := eval% (List.range 285).map (Uniform2752RankFlag.table 1 none)
def t1 (i : Nat) := leaves1.getD (min i 284) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves2 : List Nat := eval% (List.range 266).map (Uniform2752RankFlag.table 1 (some 2))
def t2 (i : Nat) := leaves2.getD (min i 265) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves3 : List Nat := eval% (List.range 266).map (Uniform2752RankFlag.table 1 (some 3))
def t3 (i : Nat) := leaves3.getD (min i 265) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves4 : List Nat := eval% (List.range 195).map (Uniform2752RankFlag.table 2 none)
def t4 (i : Nat) := leaves4.getD (min i 194) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves5 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 2 (some 0))
def t5 (i : Nat) := leaves5.getD (min i 181) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves6 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 2 (some 1))
def t6 (i : Nat) := leaves6.getD (min i 181) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves7 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 2 (some 2))
def t7 (i : Nat) := leaves7.getD (min i 181) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves8 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 2 (some 3))
def t8 (i : Nat) := leaves8.getD (min i 181) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves9 : List Nat := eval% (List.range 195).map (Uniform2752RankFlag.table 3 none)
def t9 (i : Nat) := leaves9.getD (min i 194) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves10 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 3 (some 0))
def t10 (i : Nat) := leaves10.getD (min i 181) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves11 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 3 (some 1))
def t11 (i : Nat) := leaves11.getD (min i 181) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves12 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 3 (some 2))
def t12 (i : Nat) := leaves12.getD (min i 181) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leaves13 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 3 (some 3))
def t13 (i : Nat) := leaves13.getD (min i 181) 0

def exitLimit (z : Fin 11) (e : ℕ) := if z.val < 9 then e else 33

def rep (w : ℕ) := ((1 <<< (16*w))-1)/((1 <<< w)-1)

def scatter (v r : ℕ) := (v * rep (1280-r)) &&& (rep 1280 * ((1 <<< r)-1))

def splitDecode (up : Bool) (x w e : ℕ) :=
  let data := scatter x (w+1)
  let marked := data &&& (rep 1280 <<< w)
  let mask := marked >>> w
  ((data-marked) <<< e) + up.toNat * mask * ((1 <<< e)-1)

def inflate (T : ℕ → ℕ) (M : ℕ) (up : Bool) (c h m : ℕ) :=
  let w := width c m
  let group := groupAt w (T (c*M+m)) h
  splitDecode up (payload w group) w (group >>> (16*(w+1)))

def fall (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => (p-m) * fall p m

def terms (T : ℕ → ℕ) (M : ℕ) (up : Bool) (p c h low : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => if m < low then 0 else
    fall (p-c) m * inflate T M up c h m + terms T M up p c h low m

def layer (T : ℕ → ℕ) (M d : ℕ) (up : Bool) (k p c h : ℕ) :=
  if c+d ≤ k+h then
    terms T M up p c h (h-(c+d)) (min M (min (p-c+1) (k+h-(c+d)+1)))
  else 0

structure LawBox where
  C : ℕ
  H : ℕ
  M : ℕ
  d : ℕ
  T : ℕ → ℕ

def box0 : LawBox := ⟨34,19,1,0,t0⟩

def box1 : LawBox := ⟨19,13,15,0,t1⟩

def box2 : LawBox := ⟨19,13,14,1,t2⟩

def box3 : LawBox := ⟨19,13,14,1,t3⟩

def box4 : LawBox := ⟨13,13,15,0,t4⟩

def box5 : LawBox := ⟨13,13,14,1,t5⟩

def box6 : LawBox := ⟨13,13,14,1,t6⟩

def box7 : LawBox := ⟨13,13,14,1,t7⟩

def box8 : LawBox := ⟨13,13,14,1,t8⟩

def box9 : LawBox := ⟨13,13,15,0,t9⟩

def box10 : LawBox := ⟨13,13,14,1,t10⟩

def box11 : LawBox := ⟨13,13,14,1,t11⟩

def box12 : LawBox := ⟨13,13,14,1,t12⟩

def box13 : LawBox := ⟨13,13,14,1,t13⟩

def digit1280 (x i : ℕ) := (x >>> (1280*i)) &&& (2^1280-1)

def rounded (up : Bool) (den v : ℕ) :=
  Nat.shiftRight (v + up.toNat * (2^den-1)) den

def output (F : ℕ → ℕ) (up : Bool) (den : ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => (rounded up den (digit1280 (F c) 15) <<< (1280*c)) +
      output F up den c

structure Raw where
  blocks : ℕ
  prices : ℕ
  guards : ℕ
  fronts : ℕ

namespace Raw
def read (x w i : ℕ) := Nat.land (Nat.shiftRight x (i*w)) (2^w-1)

def block (a : Raw) (z : ℕ) (g : Fin 4) := read a.blocks 7 (4*z+g.val)

def fee (a : Raw) (s : ℕ) := read a.prices 89 s

def guard (a : Raw) (b : Bool) := read a.guards 8 b.toNat

def front (a : Raw) (i : Fin 7) := read a.fronts 225 i.val

def normal (a : Raw) :=
  a.front 0 * 2^7 + ∑ z : Fin 6, a.front z.succ * 2^(5-z.val)

def force (a : Raw) (j s : ℕ) :=
  ∑ z : Fin 6, if j+z.val+1 = s then a.front z.succ * 2^(5-z.val) else 0

def free (a : Raw) (j s : ℕ) :=
  ∑ z : Fin 6, ∑ i ∈ range (z.val+1), if j+i+1 = s then
    a.front z.succ * 2^(6-i) else 0

end Raw

abbrev seedSlot (z : Fin 11) (i : Fin 4) := 4*z.val+i.val
namespace Raw
def weight (a : Raw) (z : Fin 11) (D : Finset (Fin 4)) :=
  ∏ i : Fin 4, if i ∈ D then a.fee (seedSlot z i) else 2^88

def changed (a : Raw) (j : ℕ) (z : Fin 11) (D : Finset (Fin 4)) :=
  ∑ i : Fin 4, a.free j (seedSlot z i) * a.weight z (D.erase i)

end Raw
def fromCount (z : Fin 11) := if z.val = 0 then 34 else if z.val = 1 then 19 else 13

def toCount (z : Fin 11) := if z.val = 0 then 19 else 13

def forcedBook (z : Fin 11) (i : Fin 4) :=
  if z.val = 0 ∨ seedSlot z i < 6 then none else some i

abbrev Part := Option (Fin 4) ⊕ Bool

abbrev PackedState := Bool → Fin 8 → ℕ

def book (z : Fin 11) : Part → Option (Fin 4)
  | .inl (some i) => forcedBook z i
  | _ => none

def carry : Part → Bool
  | .inr true => true
  | _ => false

def flag (f : Fin 8) (d : Bool) : Fin 8 := ⟨(2*f.val+d.toNat)%8,Nat.mod_lt _ (by decide)⟩

def hit (j : ℕ) (z : Fin 11) (D : Finset (Fin 4)) : Bool :=
  decide (∃ i ∈ D, j < seedSlot z i ∧ seedSlot z i ≤ 35)

def allowed (j : ℕ) (z : Fin 11) (D : Finset (Fin 4)) (d : Bool) : Prop :=
  (∀ i : Fin 4, seedSlot z i = j → i ∈ D) ∧ hit j z D = d

instance (j : ℕ) (z : Fin 11) (D : Finset (Fin 4)) (d : Bool) : Decidable (allowed j z D d) := by
  unfold allowed
  infer_instance
def revPack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (revPack f n <<< 1280) + f n

def seven (A : Part → ℕ) :=
  A (.inl none) + (A (.inl (some 0)) + (A (.inl (some 1)) +
    (A (.inl (some 2)) + A (.inl (some 3))))) + (A (.inr true) + A (.inr false))

def extra (special : Bool) := if special then 231 else 0

def previous (t : ℕ) : Fin 11 := ⟨(10-t)%11,Nat.mod_lt _ (by decide)⟩

def initialWeight (c : ℕ) := Nat.choose 29 c * 31^(29-c)

namespace Raw
section
variable (a : Raw) (j : ℕ) (z : Fin 11)
def charge (special head : Bool) (D : Finset (Fin 4)) : Part → ℕ
  | .inl none => if special then a.changed j z D else 0
  | .inl (some i) =>
    if special && (forcedBook z i).isSome then a.force j (seedSlot z i) * a.weight z D else 0
  | .inr false => if special then (if head then a.normal * a.weight z D else 0) else a.weight z D
  | .inr true => if special then 2^231 * a.weight z D else 0

def price (special head : Bool) (u : Part) (d : Bool) (i : ℕ) :=
  if allowed j z (decode i) d then a.charge j z special head (decode i) u else 0

def ending (up : Bool) : PackedState := fun b f =>
  if b then 0 else series 13 (2^1280) fun c =>
    UnionLaw.Certified.terminal up.toNat c (a.guard (decide (4 ≤ f.val)))

end
def canonical (V : PackedState) : PackedState := fun b f =>
  let atFlag := fun d =>
    match f.val with
    | 0 => V d 0
    | 1 => V d 1
    | 2 => V d 2
    | 3 => V d 3
    | 4 => V d 4
    | 5 => V d 5
    | 6 => V d 6
    | _ => V d 7
  if b then atFlag true else atFlag false

def withBox (z : Fin 11) (f : Option (Fin 4)) (F : LawBox → ℕ) : ℕ :=
  if z.val = 0 then F box0
  else if z.val = 1 then
    match f with
    | none => F box1
    | some i => if i.val = 2 then F box2 else F box3
  else if z.val < 8 then
    match f with
    | none => F box4
    | some i => if i.val = 0 then F box5 else if i.val = 1 then F box6
      else if i.val = 2 then F box7 else F box8
  else
    match f with
    | none => F box9
    | some i => if i.val = 0 then F box10 else if i.val = 1 then F box11
      else if i.val = 2 then F box12 else F box13

def withGroup (f : Fin 8) (F : Fin 4 → ℕ) :=
  if f.val < 2 then F 0 else if f.val < 4 then F 1 else if f.val < 6 then F 2 else F 3

def quickDot (L : ℕ → ℕ → ℕ) (V c : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => (if digit1280 V h = 0 then 0 else L c h * digit1280 V h) + quickDot L V c h

section
variable (a : Raw) (j : ℕ) (z : Fin 11)
def sharedPiece (up : Bool) (limit : ℕ) (special head : Bool) (f : Fin 8)
    (V : PackedState) (c : ℕ) (u : Part) (d : Bool) :=
  let P := revPack (a.price j z special head u d) 16
  if P = 0 then 0 else
    withGroup f fun g => withBox z (book z u) fun o =>
      quickDot (layer o.T o.M o.d up (exitLimit z limit) (a.block z.val g))
        (V (carry u) (flag f d)) c (toCount z) * P

def sharedAction (up : Bool) (limit : ℕ) (special head : Bool) (f : Fin 8)
    (V : PackedState) (c : ℕ) :=
  seven fun u => a.sharedPiece j z up limit special head f V c u true +
    a.sharedPiece j z up limit special head f V c u false

def sharedStep (up : Bool) (limit : ℕ) (special head : Bool) (V : PackedState) (f : Fin 8) :=
  output (a.sharedAction j z up limit special head f V) up (672+extra special) (fromCount z)

def sharedUpdate (up : Bool) (limit : ℕ) (z : Fin 11) (V : PackedState) : PackedState :=
  let start := (j+1)/4
  fun b f =>
    if b then
      if start < z.val then a.sharedStep j z up limit true false V f else 0
    else
      if z.val = start then a.sharedStep j z up limit true true V f
      else a.sharedStep j z up limit false false V f

end
def sharedBack (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) : ℕ → PackedState
  | 0 => canonical (a.ending up)
  | t+1 => canonical (a.sharedUpdate j up limit (previous t) (sharedBack a j up limit t))

def sharedQuote (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) :=
  let V := sharedBack a j up limit 11 false 0
  digit1280 (series 34 (2^1280) (digit1280 V) * revPack initialWeight 34) 33

end Raw
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open FirstCover.Rank.Packed
private def readHeaders (data : Nat) : Nat := Id.run do
  let mut rest := data
  let mut prev := 0
  let mut prev2 := 0
  let mut result := 0
  for i in [:612] do
    let mut h := 0
    for j in [:10] do
      let bit := if j = 0 then 0 else 16+10*(j-1)
      let w := if j = 0 then 16 else 10
      let copy := rest%2 = 0
      let src := if copy then prev2 >>> bit else rest >>> 1
      h := h + ((src % (2^w)) <<< bit)
      rest := rest >>> (if copy then 1 else 1+w)
    result := result + (h <<< (106*i))
    prev2 := prev
    prev := h
  return result

private def readFront (data : Nat) : Nat := Id.run do
  let mut rest := data
  let mut result := 0
  for i in [:7] do
    let lo := if rest%4 = 1 then 192 else 0
    if rest%2 = 1 then
      let v := (rest >>> 2) % (2^(225-lo))
      result := result + (v <<< (225*i+lo))
      rest := rest >>> (227-lo)
    else
      rest := rest >>> 1
  return result

private def frontSlot (i : Nat) :=
  if i < 4 then i/2 else if i < 8 then i-2 else if 28 ≤ i then 9+i%2
  else if i%2 = 0 then 6 else if i < 15 then 5 else if i < 23 then 7 else 8

private def rateAt (entries : List (Nat × Nat × Nat)) (fronts : List Nat)
    (j : Nat) (b : Bool) : Raw :=
  let u := min j 35
  let i := if u < 4 then u else 2*u-4+b.toNat
  let x := entries.getD i (0,0,0)
  ⟨x.1,x.2.1,x.2.2,fronts.getD (frontSlot i) 0⟩

def front0 : ℕ := eval% readFront 0x1f3af36b6332a0a441bbe253a34e4e4fdb8addc3eaf2b09493c0000002ee7c673fc0705fc7ba00f169a1a56306c716d4730343ea7ad800000063530aae75fd2ca273bb1ef21cb35bb1dfd49ecfa04500acf70000000f39b8728689a4d0c40cfce2ca1bb67fe34fb76e55017771a1e000000190ed63edd3b01030095af5e0c818950e2576d41a0a861e4947
def front1 : ℕ := eval% readFront 0x28264d5d2841db4d363c0d7a641a82a34f7bc26fe09af0961cc0000003b54430050fdb00fadb072d91c75fb5da7081e03f06f39416380000007bbf54141c17aac2a80a0fb6e38572579acf1ee91ea12e7cff00000013941b7cf80b9da4bce814edb2d0c67216c909c3978950187d6000000208862e48cb63900eaed5042c3201c26a12b5bdcde8ff8959d3
def front2 : ℕ := eval% readFront 0xe4b5369b410bde9a49c770d9ae0634fab52e500c4c0fef13def0000016aebf0ae06ffee6187148b4a772c702c33342a467b7a3c2ab7e0000044aeab14ed99abaf3689da42ea31737c65522c799fe83fc1f92c000008cc012dc95f9b397b71e470e5437a8ae09cf2b78c3675174beb8000039d2c224911171e333473e66a60bc0e2d05818c3799b48a937430000030ca29f19d524855a34f5f93410f1f150b77e1b1bab42ce90703
def front3 : ℕ := eval% readFront 0x2f944
def front4 : ℕ := eval% readFront 0x6953017b2fe76205dbe98503ebdc2d48cb0447e39a9165c6527c00000a8b91548ee2d789f19e22628488133af56bae5774de0a751b8980000275f9f89b7f2c1fbccbab0365f12aac69419a3a59918c58ece57000005a22588d7297629e2d76173c24e8f57559270c05582a5691b32e0000169405a9628b8f89fd1750c1409827007ffc2b34954b58c21017c000042688de7863fe7ef6a95dc72dbe76dddc343ac4d17e245f7262f800005f13c94856f1f7bfb34bbfd3e6964cc7655a9e9a1028b5d6e733
def front5 : ℕ := eval% readFront 0x17ca1000017ca2
def front6 : ℕ := eval% readFront 0xd1a2d9e9b9e927d4d444fdbfac34326efbe1bd374820a6fd13dc0000145884325645ad6d96ae890ab81f36c3ae82ce40481b703f643b800003cddf25c6faaac6820991ed4bb841d5c2145c38cc4945ac6a90b000008e1b1ab4f9b9fc1cb39b1dc4929497f22b27a2b3bb5f1ec45ea6000023b3ed0be7422e19ce9e0487ecdfe57ad331eaf09ad86c39d1f3c00006b1e455a7ce459eeb51bf71e0c572a044d414aac4a62a8c28bed80000af193298b9add316bdd1ce73217cedcefbfa47cb25a2cd6fffe3
def front7 : ℕ := eval% readFront 0x1a56900001a56a
def front8 : ℕ := eval% readFront 0x23101000023102
def front9 : ℕ := eval% readFront 0xa7b75110f8a6216ab004e9547101176afb9a2a79c45973da4d1c0000106e493a9bf584a03ebd250e8f4532248011395d00c55df324e78000034d6d51d45e5120d3f4efd807f246faaa0a532dc3ec043e17b93000007b2970eb1b473cf3d4f18af0577cda46185825bd5b6fc916350e00001edaa0d32eed8af648b08df6dfa6ef61a43b7d48f20a6d22ca2ec00005b0fdfd09b0ca73726e310c73be0b80e5db63290acb9d7c3a7df800008f154006a8b2f2dd2c59b12e45b3dff0c99420b6049bc02bc8ab
def front10 : ℕ := eval% readFront 0x1ff8100001ff82
def front11 : ℕ := eval% readFront 0x33309fb26b7794648805819fddfe40ddd5fb3081209644daeec0000004a8be941f7d2efc9cd49e9f841af23b1bc65dcdb6234ffdee5800000098fd6fc9faedabc4f99d6832ceff608b584d62078d50725613000000191b8642c0c595bb502efa7cc57f267560974b44e294ff28d3e000000299ef81d2e51b525e0eecd2b2697e2e5755d8ad09e774c9cd8b
def front12 : ℕ := eval% readFront 0x12310b928809c02bd20545743e9b138ca7aee4191e6466487bff000001c8af001cba86cfa29b9cd433bc722b1cddd9ad058aa432b8cce00000503d23f41d75366091368252324d5feb41688acea6dc409dd4ec00000a741edab809e16b321c86a4c3971e465cf56093d2b07b78589b8000043e61abe3310bac8d062bc75914d368bc7089fc106f71da4a283000003c4ecb10adcca9ef151ec5fcf752c0576957bd3f646b9468bd77
def front13 : ℕ := eval% readFront 0x85522a7ecfd89d7c28cbda455ba3b766d8a0774b1135bb87637c00000d329bca810065d3c2af5a79bee0ef6b3bb617c0b0b2e2c31197800002dafedbd492082ff051416f626f29a416249b87c1a2358e08633000006a56a751dea091716dd9e6f079a76b256a83bf49c0b01254b0ae00001a94a26b3207bf1872cbff0796e035af5d491355aad14692afb1c00004e42bec0c4ffbe6797b6c49bcfeecbbb55a4460075d56d4421978000074e41c0fe6a5166a18c869fb3d82ff723e6579cc88d3b72d2307
def front14 : ℕ := eval% readFront 0x1049c079e9e985e204743fee36d7f614a80bee909a79c3bdf075c000019093f8ee5661adbe08f9d2eca4515c9a8135735d2e7322fd58f8000045ded03c49ecdf1c5050ac77a420c27ac964c82441c3db460a3700000a362704313196b6305a691dcff4536fe5b8d4f6e47e3fdf55aa6000029f52a19a0153561321d52abd069e54c73ff9bf444e584b1f45ec00007ecaeff50f0d7a29eb1620442b155d53dce8599c482d8151879580000d3e8f49c8c261e1e233e72df0e1d59e2f91211f348bbab58381f
def front15 : ℕ := eval% readFront 0x1d10100001d102
def front16 : ℕ := eval% readFront 0x2659900002659a
def front17 : ℕ := eval% readFront 0x413a0eafb9722579f9049da8b077679a68e97d4a43a1fbbf8ac0000005d89f1c5347c6995f0dcd49c55ca00617ef67bd25d1e0340c18000000bbe2356366a92f3e7b91dc0fea8e50052f20537d30d1513f4700000020261bc82241fe6b1c3d5bb894e68a58563bfbdf02c16a5b8ae00000035183a80c504e938154ef58de583328c727f697e14700ffc2f7
def front18 : ℕ := eval% readFront 0x1705cd56ecc3c41bfe7fe4a884aa1d4b02f3c230a07f15e5b6ef0000023c32bebe700188681b2c3f0a32fe4cf5332b7c0e7a1ff7fabae000005d68335e1d122c676d36e59c2c3b5424eafb6e90278f38f931ec00000c398075a48ccac0be0b670c43157089a8b55e4893083d40553d800004fa038f6420aa5aef734e6eaa47dcbd52762330741b584f11fd7000004a46cc2a4f19b2efbe192924a2da0056b7ec003915365d765f2f
def front19 : ℕ := eval% readFront 0x141f5c5969cc286f2e556f7f159c20749fb838314e22464d394ac00001ea4886d1363e14b8a8edf726a159dedb6ed9b1f9b07c3faa06b800004ff70c4f86683afa3635fb53f9f9d85f7d7215f0abbdfb13f76300000bb434283fb68ecaeaffcca64097c986459b0e92e74cad3abea360000310ac86fd612adc33ad6e8c50061b33e38bf708432a91e0b59f7c000095024c474b6a80b7550eac70dfdf2f42630ed37897a8a574ecd5800010297bfb86da9d6e8e4dc07cce73b2ff72b6899ec4b6b9361f66f
def front20 : ℕ := eval% readFront 0x29d61000029d62
def front21 : ℕ := eval% readFront 0x54101a9f0870d10b97bff1414a25ece9c214ac74743fed492bc00000077da3df6dfbc88d49086f18bb813698e622d5af79fbaa27b6b8000000e5908f9117400fd326b55f6ef1e277637fc6c1b8d354b13a2f00000028eaf15ccf2de3541a475747c3eb0707b46e8a33be47dce7446000000434e38380e066464f8e72eb6c323295d6efa917d0617b53bc5b
def front22 : ℕ := eval% readFront 0x1cf3acac985e495cb1f2ad60364a9bcb163ae91fc7acb2d86383000002c8fcf0115cf84187e9f4edd88ff4fdf63d3b9c4bd48943541be000006c5d1fa0346acf6b60e0ce6f99673c620acf32f15170cf6257cc00000e3dfdca3dc710eddbf6c53a3d932f5e758c9d47cbe27eb73843800005e06d186a21375b0b33ea8d8364581d34612d92f3f8d39b8042f000005c9796331e3207130d064b28388f1e09f6cd9d31f18cacd26a1b
def front23 : ℕ := eval% readFront 0x18b92bbbd742bba120fe87e07b334a30654b6707b2f4970d656fc00002550f49844102647192e21165dda72b7f4d84d4b347a22711ecd800005b3f8bec432e93089a83ba0b3c6ab374fe7eea455023de991c6f00000d5fce03d5bd49c7575f4e8c3ceab26c0e808d7a823e36a5cf33600003914859503d27e6960d50df428cceb13dc4bf53f920c8c366ea1c0000b1904536d10742d6c596d0796702cb710170f6106f2a61d17499800013b3787c70468c03d5354f7ebb6dbf37570ca85783df9f7e673a7
def front24 : ℕ := eval% readFront 0x2d87100002d872
def front25 : ℕ := eval% readFront 0x6b99d436e72542d02ce93dee5d0de1efe5edb31f73a7f17376c000000988714469753ee08b1b396a8b7b2ad450f115982e142f9c43f800000116bf96c082d97e6b21dca193ddf7d02730ebec4e679d60495300000033b4f7b9a918a34d32ae076bd337cb3836c1a5fd9c23c2672c60000005651da7b0d0e220c87000b364db19ffc886c037700e48cd88bf
def front26 : ℕ := eval% readFront 0x243317059fa549daf9d6feccf8daab5aacda091bac3903e744170000037303f7c8873abdfd9260c66a88b0758149ba2cb086dab877b1e000007d4a859f04c8619a72a2512965291feb759129b3058e7342b4ac00001088d450648f2c408b60b1398e3891996893146a4d844f8d7463800006ef41805b7b0912503401255ebf9f90ba08fc32b2464ed32f46f0000071c7779f13bca059df0a4393165d6abd31ad858327c44e3bcb37
def front27 : ℕ := eval% readFront 0x1e39d8551c8a35e5c1e6d4c896b70403b24cf06df9ab8b346134c00002d3e51dbb83c2a0eb13a831be5f95349458b15cf12418a27bc098000067da7dcaa2117e78936775708a60916e64a92427d6bd862391db00000f3dba6020d5f8e9b101b9492b450edce00da433e0f91f35ef10e000042368ba2ca2cf72a9fe3625555817af1f7f46ea497105174c07fc0000d3cd65ead8d4c0270657fa49026a382c43e9a099ea1592abdce9800017e811b54d328a6061ae41cab1e9be1991aae7bd31351aa92e18f
def front28 : ℕ := eval% readFront 0x316e10000316e2
def front29 : ℕ := eval% readFront 0xd950ffe023101882955ef36f21ce220aa5cc3c92119c689adbc0000012f17b2de2f545a83be3968b50acd16d4ab1491733008ec248b800000201a95777ad6273b139f54d313b4d6920f1bb4d3b7ac4b7f4b700000064b0ca2c13f61e3316f66ead5a3be7ad0cfa79b40c37d6ecafe000000af85069c2f80f18f8a3bd34aaa615da94b3741ef9c9c5a2a9bf
def front30 : ℕ := eval% readFront 0x446172983f7adbf0ffcec223e986d829c21bd34e478e9d1f065f0000065a12224fca97803dc008eda45527e6afdffc1b208ba4aadfe0600000be88a9dbd3e6464b74c4b15d8676f3ef2e16615f3197ce80e99c0000196d2aeb7b77beb34b6a1737b9b6bbf674a92434f894edaed28580000b0ee346b761f26db7fd790030e680242e7748cfd589495c92da700000d20f89d8f0ee21103a5eef2b65c73702f292a7ed1c43d442c1a7
def front31 : ℕ := eval% readFront 0x31d955a0d82194972be8df3010bbf7366324caa77e2c14f022fec00004ad7e258d97237be7f4833fc2a4dd870ca42a2fc58383c8c3ab38000096f4cdf9e109d805acb236ebbf22dd8e9025a4234c9259c1270b0000164fbe2bb1ff8fa94716b5e4b01b9c0750d271f00ad65d03b3186000065a0ef0bc0b6a3d0cec06db4ec85000dc3bfe83edd2f2c29a57cc00014aa823c2603bbd6c3b441bbb8718b9cca2160b4ad478a469011580002049d2d75102ebf15739cb4d95db11e6b81e073dc21d12d97cbbf
def front32 : ℕ := eval% readFront 0x3e76100003e762
def front33 : ℕ := eval% readFront 0x2b732c5c3538e19164dfdc7f332d3b0893243b03bbbac252728bc0000412afdd8c86920f697ab569b6449719910d1333fa57e6a51931380000859cc51b56d2cfcb19af91dfdfa613567f7964dabf031320ae0b000013a2f3d48ae3abfe1e63790687a791b557593fcf1cc786af73c4e00005796204f5bbbef4d04505a6a9f052a5c8a1ad444e92f078fbbe0c00012063a7631cbf372428ea6ec3710cd163f7899cf5c93fda01338780001dc17ec4a564f594403cf7927c240bcea9ccab3d37d5584ce81cf
def front34 : ℕ := eval% readFront 0x39e41000039e42
def front35 : ℕ := eval% readFront 0x1dd60486bbd750fadb4391cdd5b03f449d40d53119a5e10e7acc000002a71958732488e7235f9af5139ab6a989d5b2e23b790ee1259380000049394aa9fdbba296c3f45493e1eb87c5e767d7f3e91ca84c6db000000e49eab9a8fd8feb500ebbd76ddae7f31e050b7847672c962bce000001548e6c85ecd7f120e49f2cb79258a6e4a8b2747b78baf0dcbd7
def front36 : ℕ := eval% readFront 0x9b45050c3dbe980e381f4a2b08f4de2a43286e3fc1b152de99ab00000e5db2e4bf82ca10aa54b96ee50e4f6d882c42d541dfda78d5fde000016d6677685dd644adf0d8287f85ab6f0f04a35aa1c367f189575c0000340654c57e0ea28db17210c41317b39611331bc5882336432089800016808c20359a894b5116b31123a661b61676e2d3e706a8b6311630000177a5dd8dcc8061d48b1ee1ce505f978ed53443704b9451454db3
def front37 : ℕ := eval% readFront 0x46299904c27fb1cefa97d5a2b3ee29d43f0e7b497e743cc4d1cbc00006886dee8f9ce463110de6117cdaa2c5a1dc40743a243f3ed0e4580000bf9271d59be20dc86d4809b4ff113f582b089663ea2758fe9eb700001c5e0c950b95e7c11c9b7983ac352fa458b7a59074c7ea4b08dd6000087181b2c262ed0de3d8bf3d0634c320599c528a17030284ecaaec0001c3d48a9f32e9c1a3769c816de562f577cda9c65123066d53057b80002b89548794c21c3cd9cb65dd3c01713ba7f643992af3a55d01f47
def front38 : ℕ := eval% readFront 0x73deadcc7cae39f2517a93960a8d843f40876666e600bcf9be86c0000aab9afd3092fd7d528f03a80bac9e686959277b9a87c3a76c01d800010e40075457ee334bcad6d6d51bc1f1da6fd2c233b7d4eb5e231f0000280b005c4f545f34c13d5bb7b6ca61f9d8d3e24acf499bd503f560000cfd92aea787cc7f314f687c85f69d1452f3d9219386a17e31bbec0002c34b17de7e81ff0b5a7bd48d16b00ac0279358d465939e67107180004436d35b8ad906a17d0eff91e23140d2e5b172b5514b9019c9e0f
def front39 : ℕ := eval% readFront 0x484f90000484fa
def front40 : ℕ := eval% readFront 0x58f21000058f22
def front41 : ℕ := eval% readFront 0x625d0a1f86950af8d7b02077b093f7e14bf39f09ff7cd7fcffddc0000916ddfcb60eba4908f90f70a8bcadafb5ab3bddada1e67dbdd6f80000f16ede00ec6213825fa2397b9831c1245623c964449ca4a60087000023c457ef00b860ad177d8bef3fd7d139b7b7cb7ec7b0d466245de0000b47b85f4c4246bb366f1b260798d46ec9da3e990b39b4c865e75c00026297616c328dce051769582cecfdb681574e2853c64e41a76b0580003ad0482cf74bbfeff73e55794e7c2919a0ee3f46dd007f91c953f
def front42 : ℕ := eval% readFront 0x53251000053252
def front43 : ℕ := eval% readFront 0x6d2cb5433c9d4dc9ae13ea467f6996d02ed9ae10309fd1b8f94c0000098fbf99eefe851f7fbef521d6a39bc6e0756e3abf44113f797f80000106b8ea56313fa76782a87d1d36200f72d9757d1395652ed1b830000030f560f0d455148b0ab513a121a7bbdd628991d3bde92a0d494e000004eeb567ba53976bcbf75ed79d3c7faf50972b5b05236219b64d3
def front44 : ℕ := eval% readFront 0x1f0f7d0b1fe926f6fc9c2a724cbe67bd3fa0f207bc6187eb9129b00002cd131599c64bbccd75c5219f08e9d5ebbf36cfeb15126b3f9b2600003d9926c6348a1fee5fab74383266563027affac295bd2b88fa84c00009663b64cce703aace0386fcb8aff98af60bad8d4944548d32b4180003b3a69451fce6966d796dc21641a0c1db581502d0ac284e6da03b00004825cdfa5d9ae4589bf8d1a0a8a304cd5bfd8a2b9e6ab197817eb
def front45 : ℕ := eval% readFront 0xd962f87db3fb3b0ad54a7ddff2a921814b7b00c9ca02166128e3c00013b5f99bc6240b89c9f6aff0163d1103fa525de46a1099a987b9b80001a6c385d2fe00c334fe05c5cf74621bfe3dcdefa8f151ee9db3ef0000435c727738c4746f22775e092836ea15ce875cbeba67eab39edc6000162c200a9e475aaf5513049ce2d21726fce73e5c37ba62905ddcdc0004d0a973ddc8f4ce2369d021427ab46ef5d279446f705247457c2180007bec3354dc1b4b0a1bd97a719c2e01d7a9aaa2df34fa5df8dc403
def front46 : ℕ := eval% readFront 0x152baf433f57d262cf65ea19a403cbc1e50da6b9eb83b51a8d25dc0001e6ed9a6e46f5af0ed071258b5cb8f57f629326278f856a3b15f980002ac42e18bbd21d562924455a9fc85cdabccded5b9c0370ea6bae30000655d78335c4d37567af803ed565bcffe654cdea55e2eebe18d0fe000204bc9d2beb683785e6ec656c79cdc0ab9f85225c25cd5a6c490dc000720be7b86c4423621c5b764adc9fe0dbf1ece7233aeb8df8f6e038000bf60ca2f14eecf69da20a060b5725887f4856ef3b8fb03492a6eb
def front47 : ℕ := eval% readFront 0x72d81000072d82
def front48 : ℕ := eval% readFront 0x89431000089432
def front49 : ℕ := eval% readFront 0x124e7e5c109bb4845b36c8711e8a1cf36cd414928f0c03f9f338ec0001a6439c56f0df438e63cd03001beb05cea42786e4b69770c59451800024859784e675468ac34ba00f22ba9c105ce74dc4d9b069b5120db000058aacd7b86182468d77430817bbd6a7a39eba7aab66c98eed265e0001c8d37da23a4829341c47a75ce86b53ec33358c25e0a963f8d71cc000644a1eba4831ca7268c43343640828ec316d73279e5a58bd08ac38000a5f08af631b582e2508a91772747a54893bf92aef59211b47e7fb
def front50 : ℕ := eval% readFront 0x817e10000817e2
def front51 : ℕ := eval% readFront 0x3a4757a7c2cc3b56f4d494125c0a1c06fe744d162acbc9967e84c00004e48f328a8897388ee1096cb83a560b5c395ec0cc02018db79bf8000089085ef4f6f2311e30dc9fbf290f0e2e28238cf7349eae3cf0ab000015830b4cd72405321b7655964b48826e4957624c013e73676083600002a9800f1cc62f226a38066436e9ef9999298cf1111ef5b40b5837
def front52 : ℕ := eval% readFront 0xcebea6cde3375c4419debd55a550594d460888ed8207531edeabb0001035a4f020783a9feee13af66f7c5a0c0b51ab9ca9573a56b782fe000192c50c96651e49ee1d6d8038ad9b3766448ce43a1f75f554c6abc0002fa731b739f05211c795bc2e93ebe8aa3005351566a1b0c620e178000f26c685ebe45250267ac51c07789efcad4c09cbf53a29cbd2c1d30001b2bab22f5cf833786186412b3bbcdd94e9b4ef4680fe1a2b9990b
def front53 : ℕ := eval% readFront 0x5403f5ec3719ecd70fa60a65460be7ee019fc8192862161046553c000660d5f29c87b4a044b6dbfc08f028cc2f18aca91b1e75e6e5f32580009d02e730b6fb9923ff9a9c8bbdf2b4224e3b6d76b25a04d2e8c0700012b6b7dcb610881ddfd1af74c07cbeaad0802b466c7a26eee1c5660005751377305d74269002ba6d34bc115b2010945b2f3c33411266e9c0015181a85e8533a6b690569a019248c5e6bbf5ad4766682c1446e158002a14ee170d7350843cd08bbe5f000654784309699724cc13a4ee27
def front54 : ℕ := eval% readFront 0x7d9131c635ced3fe9e6181d40117b4f71ebd14a8046c1fa077fdec00097dd796a0f86a7bc51a1b6359a5f62dde25a302bbb968540f752d8000e6b0ae0d82bc27ed0b1e856091d832af40088688c595d397c39870001a18518b867bccf0cacc07823e0781b978391c266c69a1db2a145e000760044fad6f4c029c45000f69178f4aa80b0e19dfd09940382289c001dd127e1ae64df0c195bb5f3d26a0ecb81f844bc8b49410f7ebeff8003a00a0383154b12c79d65534743d6a9614b980182025a1734cb827
def front55 : ℕ := eval% readFront 0xe8ae90000e8aea
def front56 : ℕ := eval% readFront 0x10c20100010c202
def front57 : ℕ := eval% readFront 0x6e0604eb4ad25dcb8ed7e0f4f51ce036418a1a6dd227bb0f40bc9c0008531a46883ba63471952df0b3c6e8fbb94c12bfea17d0464dfe5d8000cafab550742f3c311a9ee10a9409d8e0869768eecc736fdcf77ef000175dd8f05bf83f70de27df41f193df1c2bf33e14b28c2d551aeaf60006af7ad4273a351b20b8ee8ebc26837948d4e8ebe0cea9ea0a3fcec001a8e01dcd3f7c664077bd50d1004e8956e7010fee300ed4535aeb7800337e549ec733bdbcca366480270cdf058814151c236ec3e2617a8f
def front58 : ℕ := eval% readFront 0xfff010000fff02
private def inputs : Uniform2752RetainedFeeWord.Inputs :=
  ⟨dated, (eval% readHeaders 0x49494013d3de52014317e5201c79bd8201410fd2e01834fdde01490d005c4c771805140f6c805d4b7c8f29014905f1fca405d4afc6ec1014d09ef3a5c05e4afc5f8901510bf0fc2405f4b7c2f8301570df03b6405f49fbff7de5205643fbdf79e5205ec97bbf75d82056c3fb9ef7d2e05dc87b8f6fe2e03b6f6b00ed3d9d3580ecbd8f84816715ec3d7f82f2903aef5b72905944facf57dfbb040eabd4f7be9703a8f4fe33c5c15d11e9bd2f88816313749e1e9ac0e8fd1785f0901adf83f05e5215f11e87d0780b9485844dcff91efdd820e7bcef8eef7d2e15f1338df19e2e0e73cdf89f11e1215f1139af0f4d60386f0be660398f07e0bca4397f2de07c0795f290727e4bc8f7eec10e43c7f7df1ddefa5c071be33c5c1c55c4f88806f3e1e9ac1ab767f0de17c240debb9f83f05d8e0703e02d8e037fefdd820d5bbef7cef7d2e06f5de7bc7778353eeddd7ba40373ee5dc61b8747edfdbbb6f6c81ae76bed5da7b1c368ecfd9bb2f64ec701b1761ec1035febdd77a5c35ce91d23adf5ab4906add1bacf58eaf06ad6abd53a16c686a7d3fa9751ea1b1ad2ba4f48e8fd3fa774de99d2f5d11d2ba4f48e8fd1ba2f44e87d0b5d110035b5c00eeefc4e00eec9c4e01734db8600ecc1b1a012f01be200f2bfbb6011ae3bc600eeb5d06011edfceb89c03c2dd89c047b6f40dc300f4b9bf3634048b773fdf100f8bbcfa0126ddcf784c03f2f73cddb0128d9cef9d7138100bfce79c7138126d5cdf9b6e180cd77e6c68122d1cd399ef880ccb98c04431730e5fc26040b072ee5bbb6043b172ce57c1789c0cab81589c10cc5ca794700dc30327e4dbf363410cc364bc3b7c40c9391ef480645c2b84c0c8790707ddb042b0d8ff06e0bc4e0c7b8ef02b1384230cc07806e1831ce37bf77e6c6841b0cc3f876f8831ae33c637a4104c3c5ec2f857098316e2bc2383eed8060dc1789c18a703e056270180d1cdc30c4b88f10dfbbf3634061fc3b7c4186f0cdebbd202fbe17c2b84c16fee7e11c1f76c2ffadbb06e0bb921826dfe07c0ab9241304301e01b862ffad3dfdbf77e6c682fbdf7beb7cef885efb2f7b6f5de9016def3de5bc60bc2bbf776ed80bb375eeadc9174ee8dcfb9b72d7240b0f71ee2dc30b836fededbbb736342dbd87b6b09ed9db1413045a7b5f6b6d5da92cf969d696d1da19a6b3e597b2b676cdd999a6b17626c3d97b2b64ec8d8fb1b02c1b17626c3d85b07606bfd7daf702c1002b2b400c4c51d600c29f1d60147239a600c0979460102d79fe00c695003bae677803022e73803c2d6bc8eb00c28d0eb00f0b1aef34c031a3e82ca300f4b3ac34bc032246ba803e2ceb9cef00cc93ae339c03e2b6b7d6d1d603424eb5d051d603e2aeb4d679a6034256b2d1194603d29eb1d61a5e034a56afcf500e29b55da4a02add21a3e03826eacd57a323ac0aab3643ac0553a1b34c0d297aa353e88ca303726553698d2f02a5d49a5600a4f494035b51e90d1f036a642de8dd191d60d4975a75169e875836264a7343669807ed43a6b44651835a5ca674c697810a8fda834ac0294d27a4a00529f691d21a3e0d49713da3b46e8c8eb053fa2b4f43ac14ed4e686cd30a6e0a684d35a2328c34a5c533a634bc0faa7cd2da56014a693d2501f19bb48e90d1f014768dd193320b7d17515a27444cc80a1f43669850b98342683d059460281d019fe13f67dcf99ef3d404f49e73c6778255ced9d73a67384e5271ce19be66413766dcd91990250cd79ab34c24ea68ccf99b28c2de49f99732663cc534a5c9873052fe5ecbb025ccb796b2ce5684ab4a99632be568b4ca193f2ad67ca994f29651b4a54b4ca193f27567c9b93325e4ab4a54008e8f0029a9ce48028a04e48049c147580281e5e28038ae60b80299de018033a6e0580281b645803425e499c900a26f1c900d0938fe3ac0291c60ebc500d29383305c02a1ce48c0300d69591f02c02a9d646c8b00d88f91321ce480ae7590b20ce480d68d9031fc75808fb075e280d2878f70660b80ae778f31dc0301ee3aba38160239c0580602f9ee2dbff85a72408e31bc7240786fd6118eb0236c6b83af140ba7b87b1a61fc170233c6582202e1ed18e06c0b0230c5f89f00c0b879217c2d39208ab176138e482d9e516e12c231d608b2b2620c1d78a0b47920dc3f82e08af1561cc5302c9e486f03605808a313e01822690be169c9088712e24c271c9087a86311e118eb088b10e10c4183af14041b87f05c21ec3b82b0e60880f0d0de06c0b04358130ce02c03010c617c2d50210adfdc2984e5022c1dc212c231d6042183f075e28ae7708370660b81e9c15827044103c40d816077b02603c058060200bff7faa041e0bfb7f2fdca0403f57e63ac1f59f8bef7daf141f5beb782fa5f3be501f1be17bef740f4dedbd97aef542383d33d179ef34239e1bc177eef5ddbcb792f1de2ac1dde1bc177eef5ddbb976eed5d9ac1dc007c7d00252554280241bd4280453cd9c802399d818033a9dac802499400ba896a2008c5b69200bc85756a14023974a1402f205d8b3900905f6c2c0c02fa05d0b5900946175e00c28345ed44025985d6b4900c47d5d2ead4280986375250a0309e56eba767202698dd2b616060301d5d1ba16b201cfb5500ac6973a8bd94809a65736e65a480a86972ee55b4a8501c9b912850299a5c7ae36cace4071ae2db0b030291a4cb5b8b5901c4b876de02919ce15a9b2901c1b816dad240a26737f452da54281beb7b6ce50a0a06720367ad959c8165b796e6d858182799c6badc5ac81bb9abb6f0065a5dd9480dd5a6b6d692008a5b4a85057a682d9ca1403e6cf5b2b3902bf6c6dcdb0b030154b5d6e2d641b5abd5fed5db782719432d2eeca42719469ed35b6b4906d6add97914b6908e0adcd05b3823807cd9eb65672066ed8d99b616060d7caa5aeb5b6b2062abfdabb550065ad4da8832f3f6d3da6b4b692032f34768a11c0d0da0b3f047015ab3d676ce4154b3766accd98b030cbd54aa965ecb595b290193b25646c8418bb1563ec758db1923a18bb15616c4d88b0f23a602ad53cb0d616c2583b056069a65602ad53caa95febf57daf95ee9a65001d9dc008e8f39a00886939a010eed5020086614a200c8a153a008c5f002d20d78802195546802d9fd769cd0088571cd00b67b556a0402296551a5100b87b5eaa7402396d79802f1f51aaf100905b5dea3402f9dd17aed39a024975758e680bc735d2b9d4080945d5caa8d2880b86f5c6b8560805be9b402918d6ea3552e016da8f51a02898c8bd569cd016cad71cd02798d4aa0d572a0405aab4d51a51009dd4fac10168acf532027984b3558a970165ac955ea3409c610bbabb39a057eb1d628e6826984a5514ab9502058626552aa34a209861150a9f58203feafd4da99009e50cab152e056eaf548aaf51a0965f56a3da5dd5d9cd04067fd44a871cd0051a29572a040add53aa5546944093ca854fa9d056a7ed25a9b5320566219562a5c07cd49a9155ea3401ed2eeab542849e544fda8950e50a00a3452aad408154aa754aa8d2880542a7d4e82794c292d4da990043287d4b852a934a8a93522a3d46812685dd45a850144a872850051a29506a041269fb4fe9f53da5109e493526a774ea9cc134938a6f4da9ac134a614be99d32a6309a09852fa5d4b6964269278a338293525a574aa94d28a517d278a338293525a4948e91521a517c00707100222248e802098c8e8041b9ce4802016ccc8030a6d1d802196400ae7d3b200804f20600ae7948247402014447402b9d51f9c90084533c666402c9d51ea3b00865347200b6773027640229551b90300b67146a8cc8e8046223a02d9b517a2d39202315d159e333202c9a5149e13be01139b7009e5d44a604ec8044688481809c5d21f3ee474043a86c4740985d4325dcf29c9010ba153c666402133c277c042283ced803da834a19d90105a093de40c0965b40e18e7dc8e80ffa053ea23a0945b0bb9e53920406804f89e3332092591972c2784ef807fcfe9db02416422250cec80f99fb3f27bc81800c73ee474056cf49f511d005dcf29c901467cce39f13c6664024e584f09df03da544d09dd3b608e590444a19d900a332675cf790303da70418e7ace683822a27a4f38e68049cbb9e539201c738a78ccc80654749e13be0362684ee9db002da50cec88e591951933ae7548181950a98c73a67340ca9513a273c734012e5dce59c900e39c538666438225c6ccca9bf37a6ec0d99b13426e4db9b503666c4d49af35a6ac4a80d49a734a68c4a8cb95324e654d099f33a66ccca3164cb95324e654c999131e634c5a3164006a6b0020a0c26801f1742680403848c801e95475802f25498801f94c00a67725a00784906200a87331213401e92c13402a1bc9c919007e4d26a3ac02b1bc9993100804d30e00ae7130a4b402093cc183100b06b3025fc268084512fa4d42680ae6718e5ec8c8086512f25347580ac632ee4cc98802ea41402595cb08d325a00b992929e02515c8886b282134086532e25bc134092572da31c9c91900b596929a3ac01672964c402ca58c978090551610ae4b402be574a294f0239542865042680ad95927a09a08c5509d939232088532ae5549b94d1d608a5311115252c9880518a72924bc02a602215c96804d95128e514a782214c143282134028c9f93d29a134049c4ec9c919012e26c8b93726a3ac00fe2a4a5931009721252497800110ae4b40938531c651ca28310865302865048e80791364fc9e88e802764e48c804191726e4d475807907f1524cc9880e50a64248392f08651016a15c968038c95929062093806b24a47403c89b2464848f91d02340fe31c8d919008b9152263ac22243c3943c81121a42c07288321241c8290301ca2023fc7e8fb1e601e43e47b8f51e61d21fc738791c63c4778ed1d686531d21fc738e51c63846f8dd1b686530019194007c7d12a00765712a00fadb08e00744f02600b68f0ce00784d00281c42f801c90c4080289b43d8950074450de2540289a43884700764719a04c0291a462867007a471b200a86b1ae17c01f1246a88100aa651a63444a807e4b19e3344a80a8610d632c2380804b1921bc0980a45d18e31433801860cc024144548c10be005f8bd0b2023944088bb0f625401722dc25408a5116a1ac4984700598b10de04c08a4f0af0d219c015a2ac31800a910e17c014e2942d85902213c0fa1ec4a80518a10ee12a0864f03989308e009f11e1bc098211340d61a433804b89d11218c0824d07507a21c2f8026c4c85b0b2001d07d0f62540468970a21dc2542013407312611c014c4888f0de04c006b0d219c03f88d116224318001e0f44385f010a0dc4185d0b620403f80fa1ec26801d0f21443b82680750160e61c42380228430821bc09806d00f0d61a433800b02d0ca18c001e8610be003a06c2e85b0b20015c2a84d201340530a213c134001e12c2484700450861041f813001e02c0583d0760e400583705a0d419831005e05a0ac1482703e00740d8250460840f80880f01a0740d81902e05409a012c0880f01a02c0480700a00c804b), 0xa7368c6dbb7262a94a8c2af4a8c19b1a6c6d397153b14e93fa31a8c6d59b151b55a9c0a53a846d79f1d0ddbb1e2b95eac2a74a7c2d7a3150bb62ac3ab4a841d5a7051cd97053bb66b44ad4e83fd1a2d51cf93051bb6ab44b1528c0cf9ec4fd19b04fbb6eb45b35a941cb96c4dd19efd0bd6eb45b55e9c3c17ec47d1a2e50b5669c3c17abc8cf9ebd1bf7abc7cd9aacfb56a9c5bf76bc7c992acdbf76b47bd7aac7b15e8c3d98b662b1628c4bd72b47bb76a47d9b316283060c1b76a9c5b362945af568c1bd72b46bb72a47cf9af50b15a8c3a742741991a646b972a47cf9edd0cb8efd3ab467bfcf9eb51cd8efd1db8b6e2ad4e840a132746cd9aa4fcf96fcfaf568c2a342742c992a4dcf9ef50dbb7162b366945b35e943a9467419d1a746bd7aa47cf9ee51cd93053b362944ad4e7bfa51a946b76e9c6bb76a48d1a2bd1cf9b051dd8b762b566945af56840a7368c7b76e946bb769c7d1a2ad0d19f050ddbb263850a142b35e942a9468438d1a346cd9aa4ed3a6fd1dbb71e3b366946b5669c4af4a8c2d5aaed2d39b153df8f7e3b9729c7dbb6cd4dbab151b972947ddbabd5e1bf1d2efdf5e3bf7ea49ddbabd4e7cf255f1e34e3993264cbd6eb46b76a9c6b56a946b76e947bf7ea48d1a2b4eeddb158f1df454ef8fbe3c157055890e0b58d0e0b4b15a9c68f12132b55a9c4931a1b386fe0b9b762a42c182ad5971e234870e035b7669c399222b58b0e0b4b7668c3af5a8c699263368f120b2b3665c3b1568c4992a2b79116133b162442992e2b7931e1b4ad5a43fb3628439522235a14243ab16274395262369f3e43ab1624c3972a2379f3a3baaf5e3429d363b9a95233f9d363399d3a339b1626439b2e3389b363399b3633a9b362b968d1a349b323399b322b9a95223f911a135890a03499322b99d3a239911e1368b0e03284e6139b162443af568c48d120b384fe039972e238af5e2c2b15a8c28f16134870a035992e338ab562bfb15e7c3bf7ead59122137911e1358b0e0347ee5fb9972a2389d3a23ab1626c3ad568c693221368d0e03286e61b9972e139b162444b15a8c4bf56fd593261378f160b386fe0ba952a238952a1399b3623ab1622c2b35e8c26ad5ab5911a134890e0b672e5cb9952a1389932239ad5a2c0b366843bf7eb56912213893261b88d120b582e60b99f3e2bab56a744b35a9c6c35b0d699321b9bb765c6bb6aa44d35b4d6992e2b8bd7a446c17aac5d3a6ed6972e1b99f3e2bbbd7a445c78eac8d5aadd67efdfbf992a2b8952a2379326138952a1b99d3a23bb1623c0cf9ea4bd5aad47d55b55676ddcb278edcae9f3a53f7eedcaba33a5bd80f5dac76e1cb2a5425bb82fde2d76edc2ea7465bc8501e2e7aedcada7464bc7cedcaba34623c8705eaf7ef5d2ca14203a82f9dad9d39fb8a13e4bb82fde2e8f1dfb2a14233ca14213c9d39f3a9931f389f3e23c8911eb29f364bb8509e307ef5d2d870deb19f3e3bb80f9d2e78e9c2d6ec9bb29f3e2bc9b364bf80fdd2f7aedc2b74c9d329f3e03c9f364bdaf3abce8101d2f7cf1cac74ddcb28509e319d39e3a9f3a4bbaf5e74e7ef9d2d76e9c2e8505e319931e389f3e3bcb16274e80fdd2e7aedc2d70c9c328305e308509db18b15e32a1422bc9d3a4bf8101daf7cedc2b76c9db28911e32a14203c9f3a4bdb13ac4e8505db08101db07ef5cac76e1cb38911db29f3debba13a4bb80f9d2d78edcaf64c99329b35eb8a14243cb1627cf8305db18301dae7cf1cae72c9cb28101d31870ddb2a3462bda13a53fb33eccf8d19e34a95213ea94a5bdc53f14faf566bdc58aacf56ad5ab8509d31ab55fbeb56a6c1c78e9cf70e1c388305db08101d308305d319f3dfb8bd7a643c78a9c0c73f1cf6ac9a2d93222ba72d5a2697222b8a7269c974ddaa76ccd9ad992a2b6a74e4c976e1b286cd59a99b2e2b678e5b29992e1b7912223a78e9b2a972df379529d3595222369121cb395261b676e5b298305cad952a0b776edb298101cad9529e379121c3578edb2a7ef9c2c7cf9bac7efdc2d911e1ba9325d37931e1b878f1bab7cf9bad9121b3572e1a2878f1bac7af5bac93260b66cd59a878f1b2b7af5b2c9325fb774e9aa978f1b2c9325db774e9aaa72d9a276ac99ad78f1aab9121bb593221b674e1a286ad59298d19b339526136a54a4c974e5aa96ed59a864b592d7efdb2d9529fb791221ba76edb2b70d59a66ab5aad7cf9b2d9529db793221b8a52694976e9aaa72dda276ac9a2e7af5aad9325bb595221b674e1aa86cd59aa8f1db33952a136a54a54a74e9aab76e9aa970d99a968b5a2d8101b2d972e037932623aa92aa4a8101b2e9b35eb99b322b8b92ae4a78f1aac9f3dcb9a13e3b8b97284a9d39cb8a9523bbbb766ca66cd9b378edb2b76edaab74e9a2b76edaac7efdb2e9325cb3b16233ebd766bbbd2af4a64c58268d160b78f160b564bd82a931a13364c97a6931e13370d99a668c98259321fb470dd9a68f1dd348d1203570dd9a76cd18a48f1db328f1603370e19a78911ab08f1a0337cf9aaa8f1df3470dd9267af5aaa8f1dcb470dd92776edaaa8b15ab28509a3074e9a2976eda2a8d15f3366c57a589120378b1203570e19a862bd82a8d1203364c57a685099b09f3e34670dd9286ed58a666c97a55ea97aa8d19db48b1603768c982364a992a74e992a8d19bb48d160359f1a7c66acd8a464bd82b72e592a8b159b28d160336cd18a564c57a754a952a72e5929870d9b08d19f339f3e3c76edd9286ed992668c982662a98aa78f19aa8f1de348b160b7a31e8c778f19ab9529cb59326135b31ecc76cd98a870e18a9972dab5992e1b5b3666c76edd8a976ed92b9529ab5a1421b8b56a54760c183070dd9a876ed92a8b15ab0ab5613bb76a538b71edc764c17a48b0e03662a58a98d1203462b97a98f160b26ccd8a462c5725911a0b26ed58a564c57a49119f336ed59258d19cb38b15ab18d11fb2870da2f8d15fb27af5a298d19e336cd98a576eda298d19c33870d9b18b0df3272e59a85aa56a974e99a972e59a960b572960c172570e19286edd9276ed992766c1722890dfb460b57a962c17256edd8a8830592f8b11eb29d3a2c56ad182564c17245ca57298b15d33870dfb660a58296ed98a672e58a98b15b338b0dfb49d1674560b97aa89119318b0dfb24a952a562c172652a54a9850992f8b15eb29d3a3466cd98a76cd58a564c57255ea57a976ed8a98d19db38911fb6a11a8466ad58279121c34911e034af1abc66edd82874e98aa9325a34972a134b1625c69325a339f3e137b3664c65ebd7af6ed98a76cd982774e98a98911a2fa74e0bab562437b51ad4660b172860bd6a462bd7235aa16a88709fb58b0dfb368c57a260b57288d120316ac982360c16a48f15fb16acd8248d15eb26cd18248b15c328909f3366c57a289119b0890df316cd582585099ae8b11f316ad182376ed9a88b15db26ad182474e99a88911bb26cd58a6850993070e1927810192e72e5928870dcb270e18a8870dab25eb16a88709eb16edd8a7870de318709eb36cd58265eb172885098b08909eb15ebd6a49b3624462bd6a358a16288911cb28509f355ea17a88911ab28709f335eb1729870d8b08909f3148912245ebd6a550a142881018ae890de319b362c56ad58266acd7a462c16a45ca17288911d32870df359f167c568d17a66cd97a78f1dbb38f19fb3ad16b4572e582991219b395260b3ad5a54572e582891219b29b360b6b1624455cb972e6ad58256ad57a670e182885099ada54a039b15e3b6b316cc55cad6a78505f3462b96a08905f3264c17215eb16a78b09f305ebd6238b11f3068c97a38b11e318911bb1870d92f8709eb06ad17a4830592d8709e3068c97a274e9927870dd3168cd7a372e58a7870db3170e18a783058af6edd8267efd8ac6ad17a56edd827970e5c3972e1c35eb96228509c318509a318505e3264bd6a15cad627830582f8505e3064c57225cb96238509db099321c360b9622569d5a78305eb45c9d727870da318505eb268d17a55cad628850982f8705eb09932244468d1a35cb96244e9d3a77efd7ad8709db0972e24468d17a468cd72460bd6235a9d6a770e17a7870dc318509eb49b126c470e17a88d19b328b15f32ab12ac48f1d932911dfb2ab564c440810208d198b19932035af5e3c45ab56ad68cd7a464c972466cd7256edd7a7830592ca345fb8af5a335b112c448301eb360b561f8501eb162bd6a05cad6268905eaf972e1425cb55a2890deaf66c57225eb55a1890ddb060b961f8509b308301e3162bd62085098ae8505e2f66cd72381018ac8505daf66c56a172e58268509caf66c972270e18268509ab06cd9826810182e7af57ab6edd7a56cd97a683059af6ad57a542850a15ab55227af572b8305caf68d17246cd97258305baf5eb559f66c97246ad5726970a5c266cd72460b96205aa95a668d17258301daf66cd6a362bd6215ab55a2952a14266c96a364c16a15cb55a154995268305bb08101e3360b559f5a996a683059b08301db1950a54262b96205aa95a76ad572581017ae8501daf448912262bd6a15ab55234c9932668d16a57cf972c8305d2f952a1c364c56a25eb95a2589962668d16a48509bb08305e33990e64362c56a36edd7268911a318911eb1a90ea438b158b18f19f31a9524433e7cf9f66cd6a46cd97268b15830972dfb4ad5a34358b162c66c972364c96a362c562364c96a46cd96a6810182ba141eb7ad562b4af0ebc3⟩
private def getRates (e : Nat) :=
  (List.range 68).map fun i =>
    let j := if i < 4 then i else (i+4)/2
    Uniform2752RetainedFeeWord.read inputs e j (decide (i ≥ 4 ∧ i%2 = 1))
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries1 : List (Nat × Nat × Nat) := eval% getRates 1
def rates1 (j : Nat) (b : Bool) : Raw :=
  rateAt entries1 [front0,front1,front2,front3,front4,front5,front6,front7,front8,front9,front10] j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries2 : List (Nat × Nat × Nat) := eval% getRates 2
def rates2 (j : Nat) (b : Bool) : Raw :=
  rateAt entries2 [front0,front11,front12,front3,front13,front5,front14,front15,front16,front6,front8] j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries3 : List (Nat × Nat × Nat) := eval% getRates 3
def rates3 (j : Nat) (b : Bool) : Raw :=
  rateAt entries3 [front0,front17,front18,front3,front9,front5,front19,front10,front20,front14,front16] j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries4 : List (Nat × Nat × Nat) := eval% getRates 4
def rates4 (j : Nat) (b : Bool) : Raw :=
  rateAt entries4 [front0,front21,front22,front3,front6,front5,front23,front8,front24,front19,front20] j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries5 : List (Nat × Nat × Nat) := eval% getRates 5
def rates5 (j : Nat) (b : Bool) : Raw :=
  rateAt entries5 [front0,front25,front26,front3,front14,front5,front27,front16,front28,front23,front24] j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries8 : List (Nat × Nat × Nat) := eval% getRates 8
def rates8 (j : Nat) (b : Bool) : Raw :=
  rateAt entries8 [front0,front29,front30,front3,front27,front5,front31,front28,front32,front33,front34] j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries13 : List (Nat × Nat × Nat) := eval% getRates 13
def rates13 (j : Nat) (b : Bool) : Raw :=
  rateAt entries13 [front0,front35,front36,front3,front37,front5,front38,front39,front40,front41,front42] j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries20 : List (Nat × Nat × Nat) := eval% getRates 20
def rates20 (j : Nat) (b : Bool) : Raw :=
  rateAt entries20 [front0,front43,front44,front3,front45,front5,front46,front47,front48,front49,front50] j b
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
private def entries33 : List (Nat × Nat × Nat) := eval% getRates 33
def rates33 (j : Nat) (b : Bool) : Raw :=
  rateAt entries33 [front0,front51,front52,front3,front53,front5,front54,front55,front56,front57,front58] j b
def rates (e : ℕ) : ℕ → Bool → Raw :=
  if e = 1 then rates1 else
  if e = 2 then rates2 else
  if e = 3 then rates3 else
  if e = 4 then rates4 else
  if e = 5 then rates5 else
  if e = 8 then rates8 else
  if e = 13 then rates13 else
  if e = 20 then rates20 else
  rates33

#print axioms rates
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
