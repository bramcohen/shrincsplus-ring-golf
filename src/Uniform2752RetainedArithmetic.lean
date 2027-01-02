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
private def b89 (s : String) : Nat :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 59 then v - 37 else if v < 92 then v - 38 else v - 39
    acc * 88 + d) 0

private def decB89List (s : String) : List Nat :=
  if s == "" then [] else (s.splitOn ",").map b89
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves0 : List Nat := eval% (List.range 34).map (Uniform2752RankFlag.table 0 none)
def t0 (i : Nat) := leaves0.getD (min i 33) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves1 : List Nat := eval% (List.range 285).map (Uniform2752RankFlag.table 1 none)
def t1 (i : Nat) := leaves1.getD (min i 284) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves2 : List Nat := eval% (List.range 266).map (Uniform2752RankFlag.table 1 (some 2))
def t2 (i : Nat) := leaves2.getD (min i 265) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves3 : List Nat := eval% (List.range 266).map (Uniform2752RankFlag.table 1 (some 3))
def t3 (i : Nat) := leaves3.getD (min i 265) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves4 : List Nat := eval% (List.range 195).map (Uniform2752RankFlag.table 2 none)
def t4 (i : Nat) := leaves4.getD (min i 194) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves5 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 2 (some 0))
def t5 (i : Nat) := leaves5.getD (min i 181) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves6 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 2 (some 1))
def t6 (i : Nat) := leaves6.getD (min i 181) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves7 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 2 (some 2))
def t7 (i : Nat) := leaves7.getD (min i 181) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves8 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 2 (some 3))
def t8 (i : Nat) := leaves8.getD (min i 181) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves9 : List Nat := eval% (List.range 195).map (Uniform2752RankFlag.table 3 none)
def t9 (i : Nat) := leaves9.getD (min i 194) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves10 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 3 (some 0))
def t10 (i : Nat) := leaves10.getD (min i 181) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves11 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 3 (some 1))
def t11 (i : Nat) := leaves11.getD (min i 181) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaves12 : List Nat := eval% (List.range 182).map (Uniform2752RankFlag.table 3 (some 2))
def t12 (i : Nat) := leaves12.getD (min i 181) 0

set_option maxHeartbeats 0 in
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

def front0 : ℕ := eval% readFront (b89 ":1TbiezF<yYXkEi[5oKGiw|JF$rGqh<vz_XGM/Ntxw.^6#@9JY.VN<qMw~Js7]3/z:Qse|520w:uh^W2=7$1e]EpM^M&zYJU1h6TcI0gv7qs_idB[]zT5P(Q9@MngOZ4g]DwO'v`)c`i<zHyTo/I/W{*tia3[:'I@j+:[oE+zIbf")
def front1 : ℕ := eval% readFront (b89 "A4uteEm6*sktn76LQ48jVc?oY0dT'0Ry3W30YsZM*}yjSd)^gRY]0x.?cuCCf`iqlW>{?]=<u}:hpe~xpH#wWB}RRc*MGiJi<vU(O|'@bLGhHD`}f.)Y@%{(X+t}vTnlys'6B'iX}O4A9u%2H4CYpQ&sxOfuU)h:$F=ubxM:<4#8")
def front2 : ℕ := eval% readFront (b89 ")`s}u?v7OYj+(3Y64d:FNE[0xhT15AP`tRW*^iHy8?kr6aPK6l3Y7U`9y]%i$5'_pU*Jg1@21N^>C]$DOHMJjh0us<lpuZ(xdavs<G8$jgdmQuM0ix9vY189'3FK<Y[w.+[`|6iIwN]YzYb*UKxlvFMuI4zb3|0?NTmpXi[9+<z#*$p<NG&D/|L)GKM^8[A<m*E@*(n3}><{ma>j")
def front3 : ℕ := eval% readFront 0x2f944
def front4 : ℕ := eval% readFront (b89 "0Zy4LW6E$TVJdCKTt]j4rADH0s*%^lb4<*y+v%1^w@|fMo0Ewq?Zjy^aHD[^qmTuf@l(4F5T)Ep1U?=[MY&F<X>$&XOz+]HR$:meOJUXUX5%[aK'e}_{7x[h|=X[6VfkZH:7nMn~`P^k>Ty4ZeXtaWB~c)xLtO|4}7a]>o07Zh[Ps.E%N/EN93T*2:'Qf]qjOM6UJT9V+g#OC$qGCmJync*^IQCk0G1O]}8RY|}|b6p?{|`<kCb")
def front5 : ℕ := eval% readFront 0x17ca1000017ca2
def front6 : ℕ := eval% readFront (b89 "=+'ndET*37f&_QpG<v`h%P&nXU[R@Pify&JEEfQ=}~=T./c~+Ov{6XKsoH$uYJo92R/.6dfy3e@JO&|]=YL'Htm76Sf%*(m:RwxWt]5u]zBf/&Uh|Las2R)tb]q&O6mWOKbI.'`5G_Bt7)n'h_~eAC^M`OmG4NKXo8ysR<m5C|9YUn{xhgri+Fs)foF82n7Ap5A9fiTon:yhfO9KC%]2dSlquCrBMbhu*HXQZRu>GW%k'Fy3Auz")
def front7 : ℕ := eval% readFront 0x1a56900001a56a
def front8 : ℕ := eval% readFront 0x23101000023102
def front9 : ℕ := eval% readFront (b89 "7Oej]QW=e>KmKp)4fe%?z8^}5b{2[pUxBbl|`%nAu{l/N_$}aoZ:0?x)M@gq&G0^qV5m:fT%Z5^xzmZlAb6uF.z~N7R_#[x8ohi|fhdHwHKOiv=D]Q)+FdgW++(mcEQbs>o~=N*XB>K)1#)O/B{T[q~Z2UIMuarUxIZk]Gnj<:/|'*7}4}waRdlnSC}FP0(}?Y(YQIke[V=9=wPipOC_LvRTDtmL6P?R6Sm5@>QaW16CJidigzI")
def front10 : ℕ := eval% readFront 0x1ff8100001ff82
def front11 : ℕ := eval% readFront (b89 "H`]M1PB7EI?eTxxs9{fTQrA~{o0=iW'G6NX?>'8{cBam#h3NIzr(Wo/)D}xq6`{FqZ/}]7y:x'#{Tky7z#RU+/MjZBO6XPXVs]REsYWZd4`SF>Ta9GcBlMG/wi1tPKhkT>S''3Y1J[A3}.YXJ(r1$c5h6U_`YhHT?pFPeogaiz]b")
def front12 : ℕ := eval% readFront (b89 "+O](5V{a8$Ok}1]@8%+*^}6a8_mlDIAW%vPc*=d&k)NvACUX?a<&@V(`Cj1w@%Bd<zXXb.U+>.)KE1>rj0C3^KA/Hm71H5u5~E&`2y:5EN_cGU@Z4mg2vU/*G*<oLxbdCP{NHa40m{YR['Q9|(:pLk2kywq.O<E^cn`b[X&g+7Gi6wJ&$4WQ/1]gfc_Osdn({Jwoe.Xt`Cuej.v4")
def front13 : ℕ := eval% readFront (b89 "3cAU4DaQSVUiUZz7xMx5EP7oyV<N1pr8Hk*t4')v'|?tg3l~tkY5/|*{q_LR~3zyuXR>Dpg8zv6&PuUZ'oK?TrK.lrwW%>f`Yj&6eYz3tB{c(@XEpKgRYZ~LfUxN75??Of'MmaqmLlciJ}40?4_uh/$`O.rx#Z3T0o4u2(y']+i#HSmiVyiOF&kCdcz<UHK2(_D9}Zmt^nN'Z>')1|RdVUhk`yP>~WJPmp^LGCnd_:k^na:Us~E")
def front14 : ℕ := eval% readFront (b89 "Be2F|/BK=QCFd}To*KeI]Ik*u6pC{>$+_&n4={/LPg`9zvCrxtdEkd.[+U8<A9_f[Bx[X35C?+Ht/A:S?0d(T~GOB+]{4phppM3D.l}{4_|@(tb#:$_f.z6o6+.uI]}<*Z3#[I4Zbkr1n`%9+?#q6>tP7]~z:JoyO6bF_Wdb9CaVXbo(?]B(oP%zUcC7kj+4b3/y@<XPKgR@Zcf+P$6n*swH^c#7EISOh2%IZop^kSC|6N{Cvb=")
def front15 : ℕ := eval% readFront 0x1d10100001d102
def front16 : ℕ := eval% readFront 0x2659900002659a
def front17 : ℕ := eval% readFront (b89 "R2rRc(sG`Wp/PQ@V>t2+JHN6V3DcRx)_%vC7h$jR[[vgNKq)I_@r6P{n=<pTjL~/WRHhx6(8[DsmD1`|/(z%S}$mww3VgkB#M[?~3FJs?vR>Cgmwt3]'mUQpNn{35zXowOG'jmIWx[uRW91%L*z0(6W~].[9mS7=HwIrKmp_7g9=")
def front18 : ℕ := eval% readFront (b89 "/f]}2I<S[IgD@VD)Y5}o<NkHRz/wN?aa+p'VPy~'NuU9ionlo*w&_FHNMII^}#%~ByCNaNfD.TQ/u(xTxQKX<[i.YcNC{MA2[=GRZTs_)>{}ju.{N|G2#2:pf<c.[&Q364~mNteKMjIw{@F4(z6O*SsZo_E:.rdBS2SK=t2e^Y9@0Z~^=+[%i{y2&m>ro[O%RK[*?3`t.L7/r*AM")
def front19 : ℕ := eval% readFront (b89 "INph`VoX(xFmUZt{fF0+mF]1td/hiL(+dZ4xIS+cq_HAYB(C]%wEHv+Sd5NxCAGbY_iM+$G`pvKvxvJ|*<#[2'toq?mp#$*U{aV&]3VZMR10%=w]p@q0Slh3YhmwXhb2fjV|MnfC{:w5RcDV&300xM^T&A+P}wLv7%#jlRmmW<*WQ*^OT:ISe9*Dj3}d~[~y%__piz_usq:df@_v~HqD1m[B~aA^=C^gxKweL'}ybBy#[N5&3{4")
def front20 : ℕ := eval% readFront 0x29d61000029d62
def front21 : ℕ := eval% readFront (b89 "_w$&j(5Tv2_N^2gpd+b?qB_6cBfO*Sw'YUj`mrU<sPng`gRhWdvx|bn}iMS}16mEU|L*@EwIr]N@o]HYk`se5QWA.voD1?HY]pN=mW%qeL0m%r.(WR1xsz>=[rr<gE7x6tgweT%zDO%y|R*.]fMaY^?6Wia(7AoxW1K:5kqW6Wxj")
def front22 : ℕ := eval% readFront (b89 "2P_Z2$u$KU9|V7~`w%HV3/4D/}6Fk8%W9gqT$OXT(KZg=C@y5'r)10_h[[blG'#~dcFlp5T35qI4{GoWg@>_E{){v*pajW##vm@TEp$ZJ^xE5t]IWV[{2j{V[j~)XvRjkpPmGn<h>UIl^4x?6s[OU5{G9zz:))uc>DhA+i&.|TPRYeCI#gc9[%H09)(}}Ktb):~vhhHD6ARw:Per")
def front23 : ℕ := eval% readFront (b89 "QXH3OJZRJCrJsc6bpk/_(}$#<r)4bWnm1`LDqM<'<}o`%KmN6{X*AHSGk/yraWk#SC}1}C.p>8(auj?K<kpG^Ml{hR}i)}NW&qazs&y$)^+Kp`hacU$bAo6HdYygzT*s+[|+oI5FV)x56`v%e7y1Ox.]^#n66$l`PiT*7#]o1c>t.RdWu)V~=?4)YHfMS3D2Sv54ySOg+.P3|ZTGAi0f)sU&BeYHdOLELRsTuyf$GtKXTA{J~`v")
def front24 : ℕ := eval% readFront 0x2d87100002d872
def front25 : ℕ := eval% readFront (b89 "oq>Jj$x.*:eEJdME@D'P`HFW|=[+u+qZnb/eN(Q)0(t$tmDPp@UFd3'+*<HRX.Q^vf}/Bi<4Z2///9[#cl@#k+.|t_%HF:.T[)xjRSa=cTZ<68Cta{OHmfBwk?H.cb9oYFpzJ)<1k{/AgYYfII(JARM($NdyN1T~QhZ}K/yBAH)U")
def front26 : ℕ := eval% readFront (b89 "5rdwpM::+NFwvOa:p4u?DBB{mIx/`:lZqfL58d1K/]}JI~8[S<Cjq49w?.&i_wI7A8?&k0=gh@>C#}H}fW.m8w6w8i^2Ep2>H90i76g$=*Dr)r#~)GNN)ry&avF{<&kt#Zb^|<uH_R[5u8A0HFhh5|Hr?xNm<QgAKR|3&C?d5fx[5F#~Qs74F(XNbQNJ62NYpY^N*4/@JxrdG0>^")
def front27 : ℕ := eval% readFront (b89 "[=m[R.Z03E:Rv6LnFAfw6~F|qP950(YI&kAr<~65b7I^5r[2Upw_CY8VHHucEb/QlgYNlb]pbbms784DhkT.<?i:vCPi=31(uCw49JX0DEHc?M&aIGaYlIl&4j{^#xJmSuacgG<oI.Cd[%#$&Y[7%#KD6w]*e(G8[Ih)854WbjmoUmYF8Y<qrO%:rC<U{`{%VVLN^r5TOeQ9YQ)>8)IJY+:hY$'h_#H[$DS'HdQy>_4B:ur/I]f")
def front28 : ℕ := eval% readFront 0x316e10000316e2
def front29 : ℕ := eval% readFront (b89 "$b/Tpw8zxq#>V:NB.nc^pV'$2_6<?{]r@1u&H(NBe%yE[Te2gp]CSgv4GM_aL'Eaa7]jvc+Au`cjVY_Q(X2feq|ld0(($zrev%*DuF#}`Ya)+M06Oq)nD1mR`MiG=v(0W#NJ~q^o*epmZ6SYiS&CQHlG_cWeO7w|A#{kJCz&*<GS*")
def front30 : ℕ := eval% readFront (b89 "Eqdo*y'?<Ciq$/}W]^7J~3#F&9*ZcZ?L9?2F&uU6TKVu`}{%XJBD<&oHHUB.kI*yU.3da8[.s7JZG<pkS^JN(vP'K`b:tt6#S==*:^D[='`xO>oKi8NON<fE+zeb_D*Yej^e={M}P=NM6N1)A(~$`z_RQ+8YR`D7QeeTC?bAV@=`#}0TRM|Wi4]~H:}~J*.fU0?8C@~deW(7}W_M")
def front31 : ℕ := eval% readFront (b89 "~r43zVT%E>zH}U0ev>90fiwcp@8}@?|o4%^(AVf}s_AI&qQQ[(Gqu`pE|zIn<=`EtbShZ`+)ma^Jq<Iwz*:FNt[?~R3vy4[RE%sqgL|udZtknGT4RD9UWRb~+WU4SO.le3Lk]HCvBArGi%W_VnY_RqOyA6oSff*EDk2HZW^W`@OKP>Avf2&6ATn+C5+?C[6}7K9}^IM&U?/:Ud^Hq.DcM3C=&&'CQ2cLp6&&HX_LO[N72t<x_<U")
def front32 : ℕ := eval% readFront 0x3e76100003e762
def front33 : ℕ := eval% readFront (b89 "sXg/U{`$:}/L6r}94`v3M{`Y1}75[dQ_U8.W8hI/QEA+[&~JQg}aZbn]l}K?o0_iwL2}'bF$uvGKXNW~n%Su&@O}j/w4lR?INda^=_piNAS5vxt/#LoRm1*tv~Bsv'|dTfG#DEO|[{y'h*x3IvG#huQs[SxD|8}T|kl*s`#(qDsXh&@{S'{so)vK@MLjTN+CQ~2]fWt6~WJ7%5)j^n+>g{7EiN2Kl<'nkUFAmr2xq:}]`bN0.S=")
def front34 : ℕ := eval% readFront 0x39e41000039e42
def front35 : ℕ := eval% readFront (b89 "&b4P*G~b94I`?~>SL*'2_n'aNQ2|[w[<YqX`)_ruLS2[a:(AbPQ%^H:i3oTCzdK~$gO+Yc}hk)~4u</lmT&E>tjo)QL8?y*#<|@trX=w#>ss]H$.3HY7QL)wN9f/e.Mx9ZCORC@)v/yCxhEOyC:nnLWWHH_+SZUq({tJ|]{NurbWf")
def front36 : ℕ := eval% readFront (b89 "oB#&N[B+sO)2@[z?<J[n=[wXn*<>D(Z$}sI$8Lun(V<rF'`VQR3MYgN7mrR(?`)29r1c+:rz&DoxIkS{[OT5x/p'aCZT59Izi}1Zog_[@T(j|{k/b0jU=tJc.CXO+e~}/X:_PO~(<kMNLreAj2j[&NX3~o}[m3ngz9um~OLLVN%mP<sKNpX6Gu|Qb%7ntPjFl&Gxq/F>)~~CKu=r")
def front37 : ℕ := eval% readFront (b89 "$I`_'8|f0$rVl.@Z1qo#}?v(IFQ/GBD<U^cr+goBrAU61$AUG8+bz7U}^qOUKN:)z~bmw+(J<JjuMCSW`gTbit'`HyVu^A4+PCib|p*SZ:W~nj|B`Qc/7edHdzN=F`c(Ce&w)=9BAM:P&U(=D2[uW'zu[^UfNp7dmKJB31Or7L=''u[UO|3X3&v{2+^v}cWZYLXC(ui~<6r=m7FBSK7?zl*Pb6bk+w*j+GOU?N+N/twwI6r6Ln:v")
def front38 : ℕ := eval% readFront (b89 "%B7P*bBKOrnxw3#az'{Lj'.d<lN~19Yk&fY{6c^}9mxcnFz.SnJu)C]Ks#MI5<<$}uD}J|9?PULEfX9YAf&++BP}E.a'33B3UG:d40$[Gu'b:]cYH]TG3x{=1]H<66</}#4sBv'x@Po8j<+<.8z[gNd9=QYBK^j8HDh3p+eFxPr^*hdiAQUV8g5|?2{MjG[7EL)2}ZN'9|&+79(adEa:F9d$Kk6Qit{wM47nL#(@&Q0Q6/3kqWl=")
def front39 : ℕ := eval% readFront 0x484f90000484fa
def front40 : ℕ := eval% readFront 0x58f21000058f22
def front41 : ℕ := eval% readFront (b89 "$|EG+kX[:`ETuOP~g354@:(kWF?yMlj>iZH~^r%vzd]n[1[Btn[<LB}fzP>(kX)'nJ+z}c<SHo<wZ'@@OZTK3uEkts<L1`a?L=?j1]_1vz&ubvEJd>^r5V(vji>`@vj|(K{/TBOrQ}c0EXWJXfmRO^XJ3]4>8VFj_bm5.BJvz%]$p$[sJBcuEHa>b>)F*DI^>=FQVM?6V')$YASB}RUSgLuI5DX@C'zG3>Mud%#1r'abL~R01#|*")
def front42 : ℕ := eval% readFront 0x53251000053252
def front43 : ℕ := eval% readFront (b89 "2LVT.qD:2r)vGWti]$Cn&H9`=DI1KKQi_7}'7*F)%Irp{yajoAp~iW#'qg25F#r0i}3N}o^xgkGtSsc.fxJv^h+dV~0`}~P]3Azyo<qM&]0G:ev]_ThuaI:9nVtupBxNIqh]HAJ*/gG>c)Hmy3C/@IW#6s]?n*uj^3&ffA@<N5wVz")
def front44 : ℕ := eval% readFront (b89 "%^O/<rW3c`<zBN'RobGS}%'.=VQ7}D@3|(DUR`YM&*m59^MYxJlQdXmWLHD`z%H(ZV6DNF)1Al0z]ye&EyiOc$rV@K7ygizy9d9D@S<z|P.:#`=j)`q{QFh7iE6~V@JM~_S)Sg8FN>QN^$ByY226X>{X{+X%V0:.82e2K4U_{8AI(^qi$b?yEXRDFNKz1?1~N^Ze+szXq*L5(Qx`8")
def front45 : ℕ := eval% readFront (b89 "'E/w.MI9MXt>s0F?LiU%8e:^:wP75<>L[8$lL77Rwp|aI6HV1jd?j$/tZ&+cGYm$C7boIY#zSU`87q[311%sI)$_^PeD6GIMLxkNxYRkY6nT({.{$n&J`[9CW2vIt{&c?O7g:b.^W#E~)<?pBbn)n*xv^r8+VuN&A$zTd6QhTJFK1Eeu/$*9{^yXAZt@0p'lZQH>Hfm.ZUQ3u1Nc&D>7VSA*dsn9IulP<?wyvCl0D&uD(Hr?@[cI")
def front46 : ℕ := eval% readFront (b89 ")k}Cg6Q3/k'xhdwVVIEd'm:]qKC?1@Wc_1289W$).liO_anl>lEud]Uu:p_9fZF&l6A~]^(jiBPQW1ZIOkP.^/Dk8l76RA.I8oTVRXK_Mx9_Qw%KKv%sj~2L=D}=Rw}g^&U~@|YfK'8s>3^{+J3#yV)/yiYTljuvZO(Vw6)$o~_ZZu0wlG.%?ucHzi^<x5ONZeM_'EFf0k[}.NxncIo)/>:a=_>[hx'bkA#k9o1=(t9@<A1|f/Oz")
def front47 : ℕ := eval% readFront 0x72d81000072d82
def front48 : ℕ := eval% readFront 0x89431000089432
def front49 : ℕ := eval% readFront (b89 "(s8C]q@)DiLJkQyerL4Jr5E1<jsXgE3/Y`6{9W}rmsF3PYxF4p5HL8W]P[i8&LP}>#OOA#`q>y[)$:/en42PT/C&X[(bN1J8J@?XV|~:V<OY2wsU'NAMAIW6t8soqz*TD)hKJBBY}lb4ou/)~:JgJ#fXCs3Z~{&qdd(+lW)]p@r^}|Kd0t8)S'B+H4seYgnNdJMbCww|mYGXy$=xsQKZ7d6B1wKt'z02x6@6&LtP2''FC)UXSmbY")
def front50 : ℕ := eval% readFront 0x817e10000817e2
def front51 : ℕ := eval% readFront (b89 "$@k2OV+j+]laz8sw~JjGi3F{Z9bTkqF{JRS#Zbewl?o>dM3uC`WrJ(vRu9237eO1gFDShx)Wo9g/8W?KKD]H_6YqVr$uaNNv]uN.'+s</qH:%_'n}a#xfv^`DXOml^~]cEzAA'{.uRXbT{.[R4]*:|$'>CW?.Ec'h=6^&41EB6/uc=")
def front52 : ℕ := eval% readFront (b89 "6Rcm*7>guryABJ[mKedC(M|u1$jbIx+&=9vn<&MCD>&UU|[V@%lY~XhLXY|Z5oZez&`}E[i<YVe]~83=c`=FI9bU/[yS8)%ldn:FUZ]ZMTC8sF|YwwO792J#0$B1C}Md.(EYvuIsL.TeT}KST+`:MEi_)*n|?jTcN@2:NJ1<F?t4EKhgS1PXTe2>O&MMl_yNC@{<:P|R&Ok#DL:r&")
def front53 : ℕ := eval% readFront (b89 "@x.{MNO'8vD`pA2:jTIH?Q=ubO4AT]}kcj7jko*7G~ogQY36VP>#>|*a`W.wIHK`etf8R'pk&>}]s)C&I1aI$dME~OVx>^[`8HaR@C23@E#L05q2&urG[Q%$o]_FE}VBZ#EOQy6arvuzKds'l[[d&|p1>N'mJAyh2FO$b${)viGa:SA'RhzXF&|Ns:5)YqEb&V_yHb|[$rLe~A7N+=8yBP7&+uDY7yxbx[g+}}3=wTj.&r_*JtKU")
def front54 : ℕ := eval% readFront (b89 "N9n?8x#0e%AgWZR0[jQ)x22}ph~lS5~s<ez@W=]ibA>pRH>'qr}}schOc=.E]zI4SnmMaPXOdXv3rnSNl?R=uOaw@89N]2)XL(a)8&6kG7jzeFzL&^mqT4}>NJtr_s}0c<~HH'28NSK#Nd1DCc64G`H['f0SN}jEH0<fa]+SqK'47Y$qyP=UWM?Od&eHX71a1`wC9y+^cSx[vzWH0d=6m~v@CZdfpazbA#//eM~Fp{]#2xs<TPMf")
def front55 : ℕ := eval% readFront 0xe8ae90000e8aea
def front56 : ℕ := eval% readFront 0x10c20100010c202
def front57 : ℕ := eval% readFront (b89 "I<R35rq&vRu_@t1JnkXs5W>Yg@@%+^s$eV5skD#dJT#R~f|JwD`5'$+f&Q*w?u(?.zac*rtn#t7%a%%S2Q5btdVFgFNpT+}Z/v`g~CjXETmEPJt^<vsfJ[A3~pr(6r:*&IjRsNLH3MfU?47s68i_EM$G+%c1w.oxEM%Td8(Dp1|Tl~PV&&@=5=_f_br+Ba7V2:C&f]M^[ypzi/p:(5_fvTmbQ[l4<PPHMs+Pg/$dI..L|STzLcS=")
def front58 : ℕ := eval% readFront 0xfff010000fff02
private def inputs : Uniform2752RetainedFeeWord.Inputs :=
  ⟨dated, (eval% readHeaders (b89 "4Q}Q@JsvOv$DdXa:k*YIr_1lHlj?|{pIkaQ|2q'?Akf#T_6r>+0mx%cI0obNtytn4dQpZ[)X|Q#cfPE8TCw_T]21(.GiN_Zhl0p'l%?y<I~Dx@&LN1{|n3{|nhOR@ev.ts[mDtHKxY1sgINMdAMYE4<RAl{}Rag@9:S0=:ROF<h?OxXLSm]apGJ?)JSTpY+&SfMS@GFMM`fGELT<9maYcg7MwT6h`yS^J}LN#nX:Jlo2|o%Hf=?g/lGW$i'3~XN^neP=0~L@I&yLGRyIn8|#%'JjmKU}OCD9eBz9i=~QHxY_w.:O#u?NuQmgp%YykGA{EoKXSh(:i&//[[)@5^oQ'a`G`DuJ~xLK<bCgT[s9.4%/l$_~#BBYN%Q>jWCTDasBg.3X)mqyk/'*u]<Jsu|1ug>p^9cE({hP=x=%P:Zd9>pmuQ_bYQggJ)tplhGY9IFI5LD5twxq&'bsgMGO:8KFNp2.1lA|VXk6Ps{~QI^Z.l1FkqUoQC*6y{G1]J*`]1izf$ypQ0c#i>(X*NkPqbF[x+KuqGH#78&A*hiUzOcJ.].:f.7trZGBR#43}{C:O`(|{rc3O:~*of:[p`T%M)[VikGt@qC`]{4|Za|NXzn/U_6OTjPQf*=ADM/.(2wS]o<^>n[|uk}`FCsW$i@<qY?<dwA<(H?6]B+D6<+i=R4J8H/=RtO:Uqy9l%f[xh.h{R|x`Cw.$CoqSn&zg(:Tob[p`8V)Rt0BS<f'7A2aWxjBs6%GvbQLbwf$$6#+UoG<NZ#1}g+^GacX~vd8WH]98*.?hwKpwbDL$*.{ML]<DLG9|NHxc7g@5{&dg)UD]6lfGIpWu.cN^ljiQ{l=WN}*aD^&?kZMolf315|fyb8~$$QXc_nL.yu9/#qFH07nQGds<^Zm}*#^#Eic>KeFCcDL^|'`q(?#`ik#P7*GJ<WhU:vV8juAra=@nsWNk7Y`SAw$6pi6s{fI(6]7oncObWkkD.z=0GGhO@|x5%[I:$>c@XuOm>T2E.J&`SkC++D_Ckx/l4y%NUP1Dh[vG9top9{6Cyv$wK=M8.VwNm7yYJ>=`J7cP.cEBia}0F}a62T1w>eQo9IsTAYD5'p1zi87q7gZd3=}%:BgUupfy_ZVNG^CL:+*Jz7LSCyV<h06Nqw>Mh(d=v7Iu{U3OE@SXVfP_f8<(+|Q4//_{MnAXmN0*gKR<8Cvi=|{@<X^xY@NQ6ngf[cpXc[n0_4Bq0^&j}h9@#u|>mu7KqISc(b/_66R:c2^VQSg3Sy+7[R5FZmIBJ@CWk~4li&{0.fs?zo(jXAdw+7K9+y=~`QN`dnuGel0s3#.Jl]aX9ZwP3tWy>V.^C=Wsuzf|br4tNrcE.oY8VsT}([xP'E0cT<D=hd)w8RN%~63[29}r)uKv+tG7TR<6Bjg7M3_J]tM?w8yHKVoLw<}y.bA^d3u0~ESM|qnipcY~Gy(<>:^rv{E>`fkT|zXHs`c>]x}j7RSa`$62vH(s9W5Y$QTR.c6'a<(*dpi<44O.DcLf$ouQ6ExTFf=K#yHyqG>dLQ6`j#UVN~lOx`)o{iG6&i^SInxi0LxVT<]+L+*[t'7>@keUR4fyX?_ztE+I~W`f9t4mo+UZ`YbSa0e}lTaAyi&X.EsJ$0e|%]&*+wEi''m[|9T7m0qcAjYqfyQ:/.203Siu[<G_0Q'Su}d[9XY)c(t:vnuPWpH.Mvcbo:5N<{B|[ztYHBEde$=0W1EQaTmG?^Y'3QnEAm$7{>v#2Poi{KFx$r_./$]FwXre}hWF7>J86(I}N+E6?Uh87w1xq3mk<kjj>|Qb&S/dTu8xN?l(nmK9B)GNgN%4D'vYU1s3BmXX3>Me3DQv}t3mk@p?OF&'Bq5=Fbd{$MJk8g'|U)vtQ]i)/V}0}yDA^2='U{~5Mt2_|a1EI7R=H^PKyZi2`&[fLA``)g2^]1$H7F4BU'KO(1lu)v#=BqdYsiGCAE//plotYdfr?>`l*WB9AWhcq0hC'w]x)DZpqiPEA)fQ*yek00^00&k)y:ErbB8Cga&c$PfEt9(Vl[iP#8]DkkaC*IwqP7BuRq+)D|gLtL*@Hp(OgeJZ{YCRFIX$9=/fO+`6CHc~b+Ho9)0?NG=nW:xbFj741<Zf$W5o%}pPOz/N^?7ycW/<=JYO(WSwAWTphEt)&gh_bQbA4|DBFM2@PJIY9y6t*M(/tIZ(PU^_Ik0y7e&VE<B9mcrN{scE+]|'8>vjyNVW('3aB.9^NM*+.t%<IY<Sl5ACoN=h>o|HZ3eae~8<h]s.?P.5&MzEIurr1@Fv~EqOv'xZ}0.8GpdJ~0$eG1oGn76jS)sJ|_FzDBD{CWtn_H+|vzy`s&ypWwFYU0YIFG7$Egonnc6zRgZrfR0KQ*lnpK4AE_|TnPH#:d]QCGi`w|J218VP?gk`atnxxQ[/n>F:RN?M8L&$Ur5}9.u{eM*{D.MS9e`Mt=C%.f#=5ATf@|UAwzs4zn^{C/xV_4%b/'jaz5*Ak%s>':d*dJVQKI'&f`mP>Qp8Vnvjy=UUTg.]_gKLGZzt}sWY32X@hohNQwIboDHl#K1$Pb|()$_~<#1|SB7F'}G1H?+4ezNtdoGv8qO(Yd4iX7h0]Fx%ugFe+hh/SZe_6bYZDS4QgWbpXfrCoRd[4k:3IB8hV{?P6=Vn^Bl0pZwkVDNLg..](87Bu#H7c]N=$faRx(r%)21F%$G[vASBGd3KdM^4/.Xq1fJ[GDtoI{$5'@i>vOeaM1%)tXOH)3sRrV)P(56[_<`MnWtBy`*[e:$P9[0m&O~]n=xJr7E}Z:K6[.RUF|VvgVwn>9/l6L:6s+1YLj=tpKp~cAlwC_t/Px{/=[qBZ5c/m7VaY*F]mogLitl(%57`]zCCcQh8)'8Y[%r^Xw.OPjH.Cac+t1Xy|T`:@K?1~p8qeki3jBtCH}L7oZAzibL3cv|hDp2o<JMGUPVxvM}(4a545f.%OFXr%l~hNEMi%3Em[F3ewJxApH}F95zT8Ve8[P#suM`]dawJ7ui$>]:+<8FDtS+w*pcPL2d:xi9#Icm26Qwrl#v8{6ST)tSvYiF>69*7k~qrH:hq+glBV`yUXXyBu$ESG.LCdG(G$gy+nDHcBz#pA>ly/[<eiRkIfpM_Mi/'CcWmWuFT*mR>5/BK%1zt(l{wvTC:JS7lb&12@b9+DNba4yrLI5lv.p(iAzqSTYg25kA=e:O'LN&PQx3(Vmif`T0t2VO%yZv&A9R~F^pd0nE|cG_[|wM8WcY}Jq]jWB6nK6@4j]`bH}o)|=vHd|tWb`N{5*_s5G[9>%Lab$.@{/fcTuMR_a$S[)iue#EuD~}/H:>dlXeJ_[vq8*gsOg>IZAvn)V%9bMA8t=j8:T`ME=fuIaa*uhv|^:)}UQ?=*8u61=sBTX{3clN'(pQD=U{Z6}|8{.sw2`dU{wg|v0[9]F}Vxt6vy?0H)Ju~|V830`(9pcZCId1k:_zJV&SDFtWaV5eY}i<Z4zypI|a=b+qoA?a<Y8cB0wL3P6|92V{jt+_fJ~)(zEIc@Qv}8]d3>q*n>J'hTRciAvnCG$r.lA)U0sr)P}sr7F@b39h]+U_(<}G.3^C=YTH?t9vVkKdyrpvgRe|D2x[=zr1%6#nJjQAeKIUs)b}3h|M?N>:MsWcw>=mSISM<:hxTdQ2|Z~YZ>N6N<2:a'&UHTH5WBz*Y<[8c]/#.?sM|Iuix%]I1%<|>:t5Ux_uZbQ)9Sp'wpxIL/iBY^`>SdYM&m7/vl1g'P*5my:j/M~h`vg/*dScNI)O+i*_A?Qe<JuSkX8C8SU8=2[a#.IY$(gp^Tj2Gq})bz~MLCUB/D'y9YQ>{ydCSND/=KT&U/Z5gbnU4$/(9KmY*hQ1v]CV7+TUVZ3bWL:4k:2hyQ{[9Kyc7VCF:^^6C@:7PE3OBs*Olc#S`*'FUj&'TORLY'E=?o0A3XC[6gVI3E#9AQ4o33?<S0#=&rt+8JHS2GON=fP&8~_F_5)fmc?'XTsM.vx2kYX*bfwmvlP}LOFK88%dW5#Pgq|2NFNVNL+ufsJk1~LQY$/(B:/LJ%ml7#%V.s}Ep#ObtWFdV=UP42ixYi2Ej{W+T0tzz/~zw?ZmSrbGjvG9PqD_bHzIb*.]MPwW4pb'wAw[sd>&$h6twp7.5#BVo~WF>tCzqtrA$#^w6<13qR<oy5=uR.2nQ1X0u=<Jjj8$VskUV+1t&][|dVbwdjNrhhuE[=BM*[qRV&JVHXbn[:?~>CHWqo7]Z%06fL7>Y|c8Jje<{zeyonWOcXg[5}e`lJsdm/?EsO|r.r`Np#l]l=^.4*t(8N^Q{y@r[t|l<#jZE@A_6~7RWKqTp[t1pKX*h@^k&:1U6P&|akPDxl(h]4OpIHts#>0djgVdr05p`L~~AR{^iN`HO&GW)0MqBSjQHAJ=|5?xd|:X2<.z/o(RCQ*4=@ZI^wLezR'*8nkBTwS9)J7{I{Q{2WR5X#z=41DqhHw~P+Z%p5?iQ<~}J2_0Mh/Bc2>vFa%Vjr%JFd7<[=Tnw>:C`W^9cXy4#1^J0<|8MJ9Yq_Q6'{6u8ij50it+lT<1l=%QX`(K1')yK{8]9$_]6%=:+387$iVr$u66A|Z0%uoz`[%AZ4{r8n?_V+|Jmzg[aF~n}DCb<zi#E|i2h7CL{7_A.vvo13>l%Noqa}QKFT[P620BmYummwvp95d~iR2Ebg|o3Ln{6^5~|@_/d^A/6Wq2)[MBXQvzu[O}W1JZHc_q552P@$Iz=X~qwiYV?CxFVNw^h<[Fa]hr/M5p3ynjjxjcae*tp&LFwFq8a5%>EIz_ALZB0==cL7W#}b]'6g5y*8?_c*rgt5+f5@Uuq`z[PZoW$pi0X@<?8PO/a)@:m<W5fEb>z9FeDefBIgsl{i2^d|&O.eJ4X5w1pUnYMqlDKG|+%TH@.k{Pbwi*$TlxW9'.#L/S+x<b[|i>8@5^q5wkmMOP|4kaEuQ5j51.C.fRG?TEI")), 0xa7368c6dbb7262a94a8c2af4a8c19b1a6c6d397153b14e93fa31a8c6d59b151b55a9c0a53a846d79f1d0ddbb1e2b95eac2a74a7c2d7a3150bb62ac3ab4a841d5a7051cd97053bb66b44ad4e83fd1a2d51cf93051bb6ab44b1528c0cf9ec4fd19b04fbb6eb45b35a941cb96c4dd19efd0bd6eb45b55e9c3c17ec47d1a2e50b5669c3c17abc8cf9ebd1bf7abc7cd9aacfb56a9c5bf76bc7c992acdbf76b47bd7aac7b15e8c3d98b662b1628c4bd72b47bb76a47d9b316283060c1b76a9c5b362945af568c1bd72b46bb72a47cf9af50b15a8c3a742741991a646b972a47cf9edd0cb8efd3ab467bfcf9eb51cd8efd1db8b6e2ad4e840a132746cd9aa4fcf96fcfaf568c2a342742c992a4dcf9ef50dbb7162b366945b35e943a9467419d1a746bd7aa47cf9ee51cd93053b362944ad4e7bfa51a946b76e9c6bb76a48d1a2bd1cf9b051dd8b762b566945af56840a7368c7b76e946bb769c7d1a2ad0d19f050ddbb263850a142b35e942a9468438d1a346cd9aa4ed3a6fd1dbb71e3b366946b5669c4af4a8c2d5aaed2d39b153df8f7e3b9729c7dbb6cd4dbab151b972947ddbabd5e1bf1d2efdf5e3bf7ea49ddbabd4e7cf255f1e34e3993264cbd6eb46b76a9c6b56a946b76e947bf7ea48d1a2b4eeddb158f1df454ef8fbe3c157055890e0b58d0e0b4b15a9c68f12132b55a9c4931a1b386fe0b9b762a42c182ad5971e234870e035b7669c399222b58b0e0b4b7668c3af5a8c699263368f120b2b3665c3b1568c4992a2b79116133b162442992e2b7931e1b4ad5a43fb3628439522235a14243ab16274395262369f3e43ab1624c3972a2379f3a3baaf5e3429d363b9a95233f9d363399d3a339b1626439b2e3389b363399b3633a9b362b968d1a349b323399b322b9a95223f911a135890a03499322b99d3a239911e1368b0e03284e6139b162443af568c48d120b384fe039972e238af5e2c2b15a8c28f16134870a035992e338ab562bfb15e7c3bf7ead59122137911e1358b0e0347ee5fb9972a2389d3a23ab1626c3ad568c693221368d0e03286e61b9972e139b162444b15a8c4bf56fd593261378f160b386fe0ba952a238952a1399b3623ab1622c2b35e8c26ad5ab5911a134890e0b672e5cb9952a1389932239ad5a2c0b366843bf7eb56912213893261b88d120b582e60b99f3e2bab56a744b35a9c6c35b0d699321b9bb765c6bb6aa44d35b4d6992e2b8bd7a446c17aac5d3a6ed6972e1b99f3e2bbbd7a445c78eac8d5aadd67efdfbf992a2b8952a2379326138952a1b99d3a23bb1623c0cf9ea4bd5aad47d55b55676ddcb278edcae9f3a53f7eedcaba33a5bd80f5dac76e1cb2a5425bb82fde2d76edc2ea7465bc8501e2e7aedcada7464bc7cedcaba34623c8705eaf7ef5d2ca14203a82f9dad9d39fb8a13e4bb82fde2e8f1dfb2a14233ca14213c9d39f3a9931f389f3e23c8911eb29f364bb8509e307ef5d2d870deb19f3e3bb80f9d2e78e9c2d6ec9bb29f3e2bc9b364bf80fdd2f7aedc2b74c9d329f3e03c9f364bdaf3abce8101d2f7cf1cac74ddcb28509e319d39e3a9f3a4bbaf5e74e7ef9d2d76e9c2e8505e319931e389f3e3bcb16274e80fdd2e7aedc2d70c9c328305e308509db18b15e32a1422bc9d3a4bf8101daf7cedc2b76c9db28911e32a14203c9f3a4bdb13ac4e8505db08101db07ef5cac76e1cb38911db29f3debba13a4bb80f9d2d78edcaf64c99329b35eb8a14243cb1627cf8305db18301dae7cf1cae72c9cb28101d31870ddb2a3462bda13a53fb33eccf8d19e34a95213ea94a5bdc53f14faf566bdc58aacf56ad5ab8509d31ab55fbeb56a6c1c78e9cf70e1c388305db08101d308305d319f3dfb8bd7a643c78a9c0c73f1cf6ac9a2d93222ba72d5a2697222b8a7269c974ddaa76ccd9ad992a2b6a74e4c976e1b286cd59a99b2e2b678e5b29992e1b7912223a78e9b2a972df379529d3595222369121cb395261b676e5b298305cad952a0b776edb298101cad9529e379121c3578edb2a7ef9c2c7cf9bac7efdc2d911e1ba9325d37931e1b878f1bab7cf9bad9121b3572e1a2878f1bac7af5bac93260b66cd59a878f1b2b7af5b2c9325fb774e9aa978f1b2c9325db774e9aaa72d9a276ac99ad78f1aab9121bb593221b674e1a286ad59298d19b339526136a54a4c974e5aa96ed59a864b592d7efdb2d9529fb791221ba76edb2b70d59a66ab5aad7cf9b2d9529db793221b8a52694976e9aaa72dda276ac9a2e7af5aad9325bb595221b674e1aa86cd59aa8f1db33952a136a54a54a74e9aab76e9aa970d99a968b5a2d8101b2d972e037932623aa92aa4a8101b2e9b35eb99b322b8b92ae4a78f1aac9f3dcb9a13e3b8b97284a9d39cb8a9523bbbb766ca66cd9b378edb2b76edaab74e9a2b76edaac7efdb2e9325cb3b16233ebd766bbbd2af4a64c58268d160b78f160b564bd82a931a13364c97a6931e13370d99a668c98259321fb470dd9a68f1dd348d1203570dd9a76cd18a48f1db328f1603370e19a78911ab08f1a0337cf9aaa8f1df3470dd9267af5aaa8f1dcb470dd92776edaaa8b15ab28509a3074e9a2976eda2a8d15f3366c57a589120378b1203570e19a862bd82a8d1203364c57a685099b09f3e34670dd9286ed58a666c97a55ea97aa8d19db48b1603768c982364a992a74e992a8d19bb48d160359f1a7c66acd8a464bd82b72e592a8b159b28d160336cd18a564c57a754a952a72e5929870d9b08d19f339f3e3c76edd9286ed992668c982662a98aa78f19aa8f1de348b160b7a31e8c778f19ab9529cb59326135b31ecc76cd98a870e18a9972dab5992e1b5b3666c76edd8a976ed92b9529ab5a1421b8b56a54760c183070dd9a876ed92a8b15ab0ab5613bb76a538b71edc764c17a48b0e03662a58a98d1203462b97a98f160b26ccd8a462c5725911a0b26ed58a564c57a49119f336ed59258d19cb38b15ab18d11fb2870da2f8d15fb27af5a298d19e336cd98a576eda298d19c33870d9b18b0df3272e59a85aa56a974e99a972e59a960b572960c172570e19286edd9276ed992766c1722890dfb460b57a962c17256edd8a8830592f8b11eb29d3a2c56ad182564c17245ca57298b15d33870dfb660a58296ed98a672e58a98b15b338b0dfb49d1674560b97aa89119318b0dfb24a952a562c172652a54a9850992f8b15eb29d3a3466cd98a76cd58a564c57255ea57a976ed8a98d19db38911fb6a11a8466ad58279121c34911e034af1abc66edd82874e98aa9325a34972a134b1625c69325a339f3e137b3664c65ebd7af6ed98a76cd982774e98a98911a2fa74e0bab562437b51ad4660b172860bd6a462bd7235aa16a88709fb58b0dfb368c57a260b57288d120316ac982360c16a48f15fb16acd8248d15eb26cd18248b15c328909f3366c57a289119b0890df316cd582585099ae8b11f316ad182376ed9a88b15db26ad182474e99a88911bb26cd58a6850993070e1927810192e72e5928870dcb270e18a8870dab25eb16a88709eb16edd8a7870de318709eb36cd58265eb172885098b08909eb15ebd6a49b3624462bd6a358a16288911cb28509f355ea17a88911ab28709f335eb1729870d8b08909f3148912245ebd6a550a142881018ae890de319b362c56ad58266acd7a462c16a45ca17288911d32870df359f167c568d17a66cd97a78f1dbb38f19fb3ad16b4572e582991219b395260b3ad5a54572e582891219b29b360b6b1624455cb972e6ad58256ad57a670e182885099ada54a039b15e3b6b316cc55cad6a78505f3462b96a08905f3264c17215eb16a78b09f305ebd6238b11f3068c97a38b11e318911bb1870d92f8709eb06ad17a4830592d8709e3068c97a274e9927870dd3168cd7a372e58a7870db3170e18a783058af6edd8267efd8ac6ad17a56edd827970e5c3972e1c35eb96228509c318509a318505e3264bd6a15cad627830582f8505e3064c57225cb96238509db099321c360b9622569d5a78305eb45c9d727870da318505eb268d17a55cad628850982f8705eb09932244468d1a35cb96244e9d3a77efd7ad8709db0972e24468d17a468cd72460bd6235a9d6a770e17a7870dc318509eb49b126c470e17a88d19b328b15f32ab12ac48f1d932911dfb2ab564c440810208d198b19932035af5e3c45ab56ad68cd7a464c972466cd7256edd7a7830592ca345fb8af5a335b112c448301eb360b561f8501eb162bd6a05cad6268905eaf972e1425cb55a2890deaf66c57225eb55a1890ddb060b961f8509b308301e3162bd62085098ae8505e2f66cd72381018ac8505daf66c56a172e58268509caf66c972270e18268509ab06cd9826810182e7af57ab6edd7a56cd97a683059af6ad57a542850a15ab55227af572b8305caf68d17246cd97258305baf5eb559f66c97246ad5726970a5c266cd72460b96205aa95a668d17258301daf66cd6a362bd6215ab55a2952a14266c96a364c16a15cb55a154995268305bb08101e3360b559f5a996a683059b08301db1950a54262b96205aa95a76ad572581017ae8501daf448912262bd6a15ab55234c9932668d16a57cf972c8305d2f952a1c364c56a25eb95a2589962668d16a48509bb08305e33990e64362c56a36edd7268911a318911eb1a90ea438b158b18f19f31a9524433e7cf9f66cd6a46cd97268b15830972dfb4ad5a34358b162c66c972364c96a362c562364c96a46cd96a6810182ba141eb7ad562b4af0ebc3⟩
private def getRates (e : Nat) :=
  (List.range 68).map fun i =>
    let j := if i < 4 then i else (i+4)/2
    Uniform2752RetainedFeeWord.read inputs e j (decide (i ≥ 4 ∧ i%2 = 1))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def entries1 : List (Nat × Nat × Nat) := eval% getRates 1
def rates1 (j : Nat) (b : Bool) : Raw :=
  rateAt entries1 [front0,front1,front2,front3,front4,front5,front6,front7,front8,front9,front10] j b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def entries2 : List (Nat × Nat × Nat) := eval% getRates 2
def rates2 (j : Nat) (b : Bool) : Raw :=
  rateAt entries2 [front0,front11,front12,front3,front13,front5,front14,front15,front16,front6,front8] j b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def entries3 : List (Nat × Nat × Nat) := eval% getRates 3
def rates3 (j : Nat) (b : Bool) : Raw :=
  rateAt entries3 [front0,front17,front18,front3,front9,front5,front19,front10,front20,front14,front16] j b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def entries4 : List (Nat × Nat × Nat) := eval% getRates 4
def rates4 (j : Nat) (b : Bool) : Raw :=
  rateAt entries4 [front0,front21,front22,front3,front6,front5,front23,front8,front24,front19,front20] j b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def entries5 : List (Nat × Nat × Nat) := eval% getRates 5
def rates5 (j : Nat) (b : Bool) : Raw :=
  rateAt entries5 [front0,front25,front26,front3,front14,front5,front27,front16,front28,front23,front24] j b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def entries8 : List (Nat × Nat × Nat) := eval% getRates 8
def rates8 (j : Nat) (b : Bool) : Raw :=
  rateAt entries8 [front0,front29,front30,front3,front27,front5,front31,front28,front32,front33,front34] j b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def entries13 : List (Nat × Nat × Nat) := eval% getRates 13
def rates13 (j : Nat) (b : Bool) : Raw :=
  rateAt entries13 [front0,front35,front36,front3,front37,front5,front38,front39,front40,front41,front42] j b
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def entries20 : List (Nat × Nat × Nat) := eval% getRates 20
def rates20 (j : Nat) (b : Bool) : Raw :=
  rateAt entries20 [front0,front43,front44,front3,front45,front5,front46,front47,front48,front49,front50] j b
set_option maxHeartbeats 0 in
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
