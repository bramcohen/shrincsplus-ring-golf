import Uniform2754ChainRadiusProofRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Sparse

theorem stZero (J : ℕ) (C : Finset Wide.Ticket) (f : ℕ → ℕ → Move) (n h k : ℕ) :
    stList J C f n h k (fun _ => 0) = 0 := by
  induction n generalizing h k with
  | zero => simp [stList]
  | succ n ih =>
    rw [stList]
    split
    · rfl
    cases f h k <;> simp [ih]

theorem stackZero (J C : Fin 4 → ℕ) (rule : Rules) (fuel : ℕ) (ds : List (Fin 4)) :
    stackList J C rule fuel ds (fun _ => 0) = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [stackList,ih,stZero]

theorem fineZero (q z total limit : ℕ) (v : Fin 4 → Prop) (rule : Rules) (fuel : ℕ) :
    PackedRow.fine q z total limit v rule fuel (fun _ => 0) = 0 := by
  unfold PackedRow.fine
  cases e : History2754.firstLoss v [0,1,2,3] <;> simp [ite_apply,stZero,stackZero]

theorem maskZero (c : Context) (q z limit : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m v : Mask) (s : Selection) (shift : Bool) (ns : List ℕ)
    (bound : c.common < ns.length + (if shift then 1 else 0)) :
    PackedRow.oneMask c q z limit debits d m v s shift ns = 0 := by
  have endZero (a l : Cards) : PackedRow.finalPrice c d shift ns a l = 0 := by
    have h : c.common < (input d shift ns a).length := by
      cases shift <;> simp [input] at * <;> omega
    unfold PackedRow.finalPrice listPrice
    dsimp only
    split
    · unfold ChainRim.evaluate
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (fun e => Nat.not_le_of_lt h e.1)
    rfl
  unfold PackedRow.oneMask
  simp only [endZero,fineZero,stackZero]

theorem runZero (c : Context) (q limit withheld : ℕ) (debits : Fin 4 → ℕ) (d : Fin 4)
    (m v : Mask) (s : Selection) (b : ℕ) (low : c.common ≤ b)
    (plain : empty s.first s.depth 254 (Ordinary2754.Second.need q (Ordinary2754.cap q)
      (28+d.val+1) 512 - withheld) b = true)
    (shift : empty s.first s.depth 254
      (256-Wave.window q (Ordinary2754.cap q) (36-(28+d.val+1)) 256-q*2-withheld) (b-1) = true) :
    PackedRow.run c q limit withheld debits d m v s = 0 := by
  unfold PackedRow.run
  dsimp only
  rw [skip plain (fun ns h => maskZero _ _ _ _ _ _ _ _ _ false ns (by simp;omega)),
      skip shift (fun ns h => maskZero _ _ _ _ _ _ _ _ _ true ns (by simp;omega)),add_zero]

theorem zero3 (c : Context) (limit : ℕ) (debits : Fin 4 → ℕ) (m v : Mask)
    (low : c.common ≤ 1) :
    PackedRow.run c 3 limit 0 debits 0 m v (program 3 0) = 0 :=
  runZero c _ _ _ _ _ _ _ _ 1 low (by decide +kernel) (by decide +kernel)

#print axioms zero3
end Sparse
end Duty
end

section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Pilot
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

theorem countShared {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (hx : Reached freq cs x) :
    x.2 .shared = x.1 .count ∧ (x.1 .count = 0 → x=0) := by
  induction hx with
  | zero => simp
  | @add cs c x k ok tail ih =>
    constructor
    · simp [feature,ih.1]
    · intro h
      have e : k + x.1 .count = 0 := by simpa [feature] using h
      rw [show k=0 by omega,ih.2 (by omega),zero_smul,zero_add]

theorem otherZero (u : ℕ) (v : Mask) {x : Summary8}
    (hx : Reached (tenFrequency 0 startG choiceR) ten x) (ne : x ≠ 0) :
    priceRow u 0 {0} startG choiceR v x = 0 := by
  have sz : baseStats .shared = 2 := by decide +kernel
  have pos : 0 < x.2 .shared := by
    rw [(countShared hx).1]
    exact Nat.pos_of_ne_zero (fun h => ne ((countShared hx).2 h))
  by_cases sm : x.1 .count < 26
  · have off (j : ℕ) : menuPrice 0 {0} startG choiceR v x j = 0 := by
      let c := adjust (radiusAt choiceR) (dataCell 0 choiceR (baseStats - x.2) j)
      have wh : c.withheldCount = 0 := by
        change (∑ i,withheld 0 (choiceR i)) = 0
        refine sum_eq_zero fun i _ => ?_
        fin_cases i <;> rfl
      have low : c.ctx.common ≤ 1 := by
        change baseStats .shared - x.2 .shared ≤ 1
        omega
      change max 0 (c.bill 3 0 {0} v (program 3 0)) = 0
      rw [Cell.bill,wh,Sparse.zero3 _ _ _ _ _ low,max_self]
    rw [reachedDot _ _ dom hx sm]
    simp only [off,mul_zero,sum_const_zero]
  exact omitted _ _ _ _ _ (not_lt.mp sm)

def firstTicks (x : Summary8) : ℕ :=
  if x.1 .count = 0 then 888206340657799846635310695105728636 else 0

theorem payMask (u : ℕ) {x : Summary8}
    (hx : Reached (tenFrequency 0 startG choiceR) ten x) :
    priceRow u 0 {0} startG choiceR ∅ x * 2^180 ≤ (firstTicks x : ℚ) := by
  by_cases eq : x.1 .count = 0
  · have zero := (countShared hx).2 eq
    subst x
    rw [firstTicks,if_pos eq]
    exact_mod_cast payFirst u
  rw [otherZero u ∅ hx (fun z => eq (by rw [z];rfl)),zero_mul]
  positivity


theorem codesSupported (freq : Code → ℕ) (cs : List Code) (z : ℕ) :
    codesBill freq cs (fun x => if x.1 .count=0 then z else 0) = z := by
  have gone (bs : List Code) : codesBill freq bs (fun _ => 0) = 0 := by
    induction bs with
    | nil => rfl
    | cons c bs ih => simp [codesBill,ih]
  induction cs with
  | nil => simp [codesBill]
  | cons c cs ih =>
    rw [codesBill,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simpa using ih
    intro k _ hk
    have off : (fun x : Summary8 =>
        if (k • (feature c,feature c) + x).1 .count = 0 then z else 0) = fun _ => 0 := by
      funext x
      simp [feature,hk]
    rw [off,gone,mul_zero,mul_zero]

theorem pilotSum (u : ℕ) :
    binSum (catalogue (tenFrequency 0 startG choiceR))
        (priceRow u 0 {0} startG choiceR ∅) * 2^180 ≤
      (888206340657799846635310695105728636:ℚ) := by
  have bound := forward (tenFrequency 0 startG choiceR) ten (2^180)
    (priceRow u 0 {0} startG choiceR ∅) firstTicks (by
      intro x h
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using payMask u h)
  unfold firstTicks at bound
  rw [codesSupported] at bound
  simpa only [Nat.cast_pow,Nat.cast_ofNat,catalogue] using bound

#print axioms pilotSum
end Pilot
end Duty
end

section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Sparse

def allowance (q : ℕ) (d : Fin 4) (u : ℕ) : Bool :=
 let s := program q d
 empty s.first s.depth 254 (Ordinary2754.Second.need q (Ordinary2754.cap q) (28+d.val+1) 512 - u) 1 &&
 empty s.first s.depth 254 (256-Wave.window q (Ordinary2754.cap q) (36-(28+d.val+1)) 256-q*2-u) 0

def debit (d : Fin 4) (a b : ℕ) : ℕ := (2^(d.val+1)-2)*a + 2^(d.val+1)*b

def clear (q : ℕ) := [0,1,2,3].all fun d : Fin 4 =>
 (List.range (q+1)).all fun a =>
 (List.range (min 4 a+1)).all fun b => allowance q d (debit d a b)

set_option maxHeartbeats 20000000
theorem allSmall : ([3,4,5,6,7,8,9,10].all clear) = true := by decide +kernel

end Sparse
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Sparse

def selected (r : Fin n → Choice) := univ.filter fun i => r i ≠ .plain .dark

theorem totalDebit (r : Fin n → Choice) (d : Fin 4) :
    (∑ i, withheld d (r i)) = debit d (selected r).card (mutedSet r).card := by
  unfold debit selected mutedSet
  rw [mul_comm,mul_comm (2^(d.val+1)),←smul_eq_mul,←smul_eq_mul,←sum_const,←sum_const,
      sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases r i with
  | plain p => cases p <;> simp [Choice.run,withheld]
  | muted a l t => fin_cases d <;> simp [withheld]

theorem smallPass (h : 3 ≤ n) (k : n ≤ 10) (r : Fin n → Choice)
    (hm : (mutedSet r).card ≤ 4) (d : Fin 4) :
    allowance n d (∑ i, withheld d (r i)) = true := by
  rw [totalDebit]
  have z := List.all_eq_true.mp allSmall n (by simp;omega)
  have z' := List.all_eq_true.mp z d (by fin_cases d <;> decide)
  have z'' := List.all_eq_true.mp z' (selected r).card
    (List.mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ (selected r))))
  have sub : mutedSet r ⊆ selected r := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun f => ?_⟩
    have neq := (mem_filter.mp hi).2
    rw [f] at neq
    exact neq rfl
  exact List.all_eq_true.mp z'' _ (List.mem_range.mpr
    (Nat.lt_succ_of_le (le_min hm (card_le_card sub))))

theorem discard (u : ℕ) (v : Mask) {x : Summary8}
    (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x)
    (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (low : stats d g r T (univ \ Cohorts.live T) .shared ≤ x.1 .count + 1) :
    priceRow u d m g r v x = 0 := by
  by_cases sm : x.1 .count < 26
  · have off (j : ℕ) : menuPrice d m g r v x j = 0 := by
      let base := stats d g r T (univ \ Cohorts.live T)
      let c := adjust (radiusAt r) (dataCell d r (base - x.2) j)
      have low' : c.ctx.common ≤ 1 := by
        change base .shared - x.2 .shared ≤ 1
        rw [(Pilot.countShared hx).1]
        exact Nat.sub_le_iff_le_add'.mpr low
      change max 0 (c.bill n d m v (program n d)) = 0
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (smallPass h k r hm d)
      rw [Cell.bill,show c.withheldCount = ∑ i, withheld d (r i) by rfl,runZero _ _ _ _ _ _ _ _ _ 1 low' a b,max_self]
    rw [reachedDot _ _ dom hx sm]
    simp only [off,mul_zero,sum_const_zero]
  exact omitted _ _ _ _ _ (not_lt.mp sm)

#print axioms discard
end Sparse
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Sparse

set_option maxHeartbeats 300000
variable (u : ℕ) (dom : Paired.History2754Arrival.domain 7 g)
    (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)

def single (ticks : Mask → ℕ) (v : Mask) (x : Summary8) :=
  if x.1 .count = 0 then ticks v else 0

theorem sumCodes (freq : Code → ℕ) (cs : List Code) (ticks : Mask → ℕ) :
    ∑ v, codesBill freq cs (single ticks v) = ∑ v, ticks v :=
  sum_congr rfl fun v _ => Pilot.codesSupported freq cs (ticks v)

theorem totalCodes (freq : Code → ℕ) (ticks : Mask → ℕ) :
    forwardingTotal freq (single ticks) = ∑ v, ticks v :=
  sumCodes freq ten ticks

include dom h k hm in
theorem totalPair {scale : ℕ} (hs : 0 < scale) (ticks : Mask → ℕ)
    (low : stats d g r T (univ \ Cohorts.live T) .shared ≤ 2)
    (price : ∀ v, priceRow u d m g r v 0 * scale ≤ (ticks v : ℚ)) :
    total8 T u (radiusPrice d m g r) ≤ (∑ v, ticks v : ℕ) / (scale:ℚ) := by
  suffices ∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 →
        priceRow u d m g r v x * scale ≤ (single ticks v x : ℚ) by
    have h0 := integerBound (d:=d) (m:=m) (r:=r) u dom scale hs (single ticks) this
    exact le_trans h0 (le_of_eq (congrArg (fun y : ℕ => (y:ℚ) / scale)
      (totalCodes (tenFrequency d g r) ticks)))
  intro v x hx _
  by_cases z : x.1 .count = 0
  · have eq := (Pilot.countShared hx).2 z
    subst x
    simpa only [single,Prod.fst_zero,Pi.zero_apply,if_true] using price v
  rw [discard (m:=m) u v dom hx h k hm (by omega),zero_mul]
  positivity

include dom h k hm in
theorem totalEmpty (low : stats d g r T (univ \ Cohorts.live T) .shared ≤ 1) :
    total8 T u (radiusPrice d m g r) = 0 := by
  have zeroReach (cs : List Code) : Reached (tenFrequency d g r) cs 0 := by
    induction cs with
    | nil => exact .zero
    | cons c cs ih =>
      simpa using Reached.add (c:=c) (k:=0) (mem_range.mpr (by omega)) ih
  have bound := totalPair (d:=d) (m:=m) u dom h k hm (scale:=1) (by decide)
    (fun _ => 0) (by omega) (fun v => by
      rw [discard (m:=m) u v dom (zeroReach ten) h k hm (by omega)]
      simp)
  simp only [sum_const_zero,Nat.cast_zero,zero_div] at bound
  exact le_antisymm bound (total8Nonneg u (radiusPrice d m g r))

#print axioms totalEmpty
end Sparse
end Duty
end

section
section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

abbrev J (i : Fin 4) := ceilingDepth i
abbrev C (i : Fin 4) := History2754.catalogue i (J i)
def levelsAt (i : Fin 4) : Finset ℕ :=
  if i.val < 2 then {0,2,6,14,30,62,126,254,510} else {0,4,12,28,60,124,252,508}

theorem menuHeights (i : Fin 4) : heights (J i) (C i) = levelsAt i := by
  fin_cases i <;> decide +kernel

theorem extra (j : ℕ) : (Pilot.actual j).ctx.extra = 0 := by rfl

#print axioms menuHeights

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def below (L : Finset ℕ) (h : ℕ) := (L.filter (· < h)).sup id

def empty (L : Finset ℕ) (f : ℕ → ℕ → Move) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | n+1,h,k,b =>
    if k=0 then false else
    match f h k with
    | .stop => false
    | .draw => if b=0 then true else
        (List.range (h+1)).all fun v => if v ∈ L ∧ 0 < v then empty L f n h (k-v) (b-1) else true
    | .split c =>
      if k ≤ c*h then
        (List.range (min b c+1)).all fun m => decide (m*h < k) && empty L f n (below L h) (k-m*h) (b-m)
      else false

theorem skip {j : ℕ} {C : Finset Wide.Ticket} {f : ℕ → ℕ → Move} {n h k b : ℕ} {g : Cards → ℚ}
    (test : empty (heights j C) f n h k b = true) (limit : ∀ a, b < a.length → g a = 0) :
    stList j C f n h k g = 0 := by
  induction n generalizing h k b g with
  | zero => simp [empty] at test
  | succ n ih =>
    rw [empty] at test
    rw [stList]
    split
    · rename_i e; simp [e] at test
    rename_i ne
    rw [if_neg ne] at test
    cases e : f h k <;> simp only [e] at test
    · contradiction
    · apply sum_eq_zero
      intro v hv
      by_cases bz : b=0
      · have zero : (fun d => g (supportedAt j C v ::d)) = fun _ => 0 := by
          funext d; apply limit; simp [bz]
        rw [zero]
        rw [Sparse.stZero,mul_zero]
      rw [if_neg bz] at test
      obtain ⟨pos,le⟩ := (mem_filter.mp hv).2
      have ok := List.all_eq_true.mp test v (List.mem_range.mpr (by omega))
      rw [if_pos ⟨(mem_filter.mp hv).1,pos⟩] at ok
      rw [ih ok (fun a ha => limit (supportedAt j C v ::a) (by simp;omega)),mul_zero]
    · rename_i c
      by_cases hk : k ≤ c*h
      · simp only [if_pos hk] at test ⊢
        apply sum_eq_zero
        intro m hm
        by_cases bm : b < m
        · have zero : (fun d => g (List.replicate m (supportedAt j C h) ++ d)) = fun _ => 0 := by
            funext d; apply limit; simp;omega
          split
          · rw [limit _ (by simp;omega),zero_div]
          rw [zero]
          rw [Sparse.stZero,zero_div]
        have ok := List.all_eq_true.mp test m (List.mem_range.mpr (by have := mem_range.mp hm;omega))
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        rw [if_neg (not_le.mpr ok.1),ih (h:=belowHeight j C h) ok.2 (fun a ha =>
            limit (List.replicate m (supportedAt j C h) ++ a) (by simp;omega)),zero_div]
      simp [hk] at test

#print axioms skip
end LatePair
end Duty
end

section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def top (i : Fin 4) := if i.val < 2 then 510 else 508
def mid (i : Fin 4) := if i.val < 2 then 254 else 252
def low (i : Fin 4) := if i.val < 2 then 126 else 124
def due (q : ℕ) (i : Fin 4) (z : ℕ) := floorDue q (Ordinary2754.cap q) i z
def f (q : ℕ) (i : Fin 4) := rule q (8+i.val)

def Check (q : ℕ) (i : Fin 4) (k : ℕ) :=
  mid i < k ∧ k ≤ 2*mid i ∧ k ≤ top i ∧
  opcode q (8+i.val) (top i) k = 2 ∧ opcode q (8+i.val) (mid i) k = 2 ∧
  empty (levelsAt i) (f q i) 519 (low i) k 2 = true ∧
  empty (levelsAt i) (f q i) 519 (low i) (k-mid i) 1 = true

theorem cut3 (i : Fin 4) (z : ℕ) (hz : z=1 ∨ z=3) : Check 3 i (due 3 i z) := by
  rcases hz with rfl|rfl <;> fin_cases i <;> unfold Check <;> decide +kernel

theorem steps (i : Fin 4) :
    Draws.ceiling (J i) (C i) = top i ∧
    belowHeight (J i) (C i) (top i) = mid i ∧
    belowHeight (J i) (C i) (mid i) = low i := by
  unfold Draws.ceiling belowHeight
  rw [menuHeights]
  fin_cases i <;> decide +kernel

#print axioms cut3

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def card (i : Fin 4) (h : ℕ) := supportedAt (J i) (C i) h
def A (i : Fin 4) := card i (top i)
def B (i : Fin 4) := card i (mid i)

theorem roll {q : ℕ} {i : Fin 4} {k : ℕ} (hc : Check q i k) (G : Cards → ℚ)
    (lim : ∀ a : Cards, 2 < a.length → G a = 0) :
    stList (J i) (C i) (f q i) 521 (Draws.ceiling (J i) (C i)) k G =
    G [A i] + G [B i,B i] / 2 := by
  obtain ⟨m,h,h',op,om,t,s⟩ := hc
  obtain ⟨hh,hm,hl⟩ := steps i
  have mt : 0 < mid i := by unfold mid; split <;> decide
  have kt : 0 < k := by omega
  have nk : ¬ k = 0 := by omega
  have nt : ¬ top i = 0 := by omega
  have fst : f q i (top i) k = .split 1 := by
    have a : (k+top i-1)/top i=1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [f,rule,op,nt,a]
  have snd : f q i (mid i) k = .split 2 := by
    have a : (k+mid i-1)/mid i=2 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [f,rule,om,mt.ne',a]
  rw [←menuHeights] at t s
  have x := skip t (g:=G) lim
  have y := skip s (g:=fun l => G (supportedAt (J i) (C i) (mid i) :: l))
    (fun l e => lim _ (by simp;omega))
  rw [hh,stList,if_neg nk,fst]
  simp only [one_mul,h',if_true,sum_range_succ,sum_range_zero,zero_add,
    zero_mul,Nat.sub_zero,List.replicate_zero,List.nil_append,hm,
    Nat.not_le.mpr kt,List.replicate_one]
  rw [stList,if_neg nk,snd]
  simp only [h,if_true,sum_range_succ,sum_range_zero,zero_add,zero_mul,Nat.sub_zero,
    one_mul,List.replicate_zero,List.nil_append,hl,Nat.not_le.mpr kt,Nat.not_le.mpr m,
    List.replicate_one,List.singleton_append,x,y]
  norm_num [A,B,card,Nat.factorial,List.replicate_succ]
  <;> ring

#print axioms roll

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def trace : List (Fin 4) → (Cards → ℚ) → ℚ
  | [],G => G []
  | i::ds,G => trace ds (fun b => G (A i::b)) + trace ds (fun b => G (B i::B i::b)) / 2

def runLate (q : ℕ) :=
  stackList ceilingDepth (fun i => due q i q) (f q) 521

theorem expand (q : ℕ) (ok : ∀ i, Check q i (due q i q)) (ds : List (Fin 4)) (G : Cards → ℚ)
    (lim : ∀ a : Cards, 2 < a.length → G a=0) :
    runLate q ds G = trace ds G := by
  unfold runLate
  induction ds generalizing G with
  | nil => rfl
  | cons i ds ih =>
    rw [stackList,trace]
    have z (a : Cards) (ha : 2 < a.length) : (fun b => G (a++b)) = fun _ => 0 := by
      funext b
      exact lim _ (by simp;omega)
    rw [roll (ok i) _ (fun a ha => by rw [z a ha,Sparse.stackZero])]
    simp only [List.cons_append,List.nil_append]
    rw [ih _ (fun a ha => lim _ (by simp;omega)),ih _ (fun a ha => lim _ (by simp;omega))]

#print axioms expand

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def slots (p : Fin 4 → Prop) := ([0,1,2,3] : List (Fin 4)).filter fun i => decide (p i)

theorem memFirst (p : Fin 4 → Prop) (ds : List (Fin 4)) {i : Fin 4}
    (h : History2754.firstLoss p ds = some i) : p i := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    rw [History2754.firstLoss] at h
    split at h
    · cases h;assumption
    exact ih h

theorem squash (p : Fin 4 → Prop) (G : Cards → ℚ) (lim : ∀ a : Cards, 2 < a.length → G a=0) :
    PackedRow.fine 3 (Ordinary2754.cap 3) 3 1 p (f 3) 521 G = trace (slots p) G := by
  have t := expand 3 (fun i => cut3 i 3 (Or.inr rfl)) (slots p) G lim
  unfold PackedRow.fine
  cases e : History2754.firstLoss p [0,1,2,3] with
  | none => exact t
  | some i =>
    dsimp only
    by_cases a : 2 ≤ i.val ∧ (∀ j,p j → j=i)
    · rw [if_pos a]
      have eq : slots p = [i] := by
        have h (j : Fin 4) : p j ↔ j=i := ⟨a.2 j,fun z => z.symm ▸ memFirst p _ e⟩
        unfold slots
        fin_cases i <;> simp [h]
      rw [eq]
      exact roll (cut3 i 1 (Or.inl rfl)) G lim
    rw [if_neg a]
    exact t

#print axioms squash

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
