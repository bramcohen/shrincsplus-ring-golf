import Uniform2754ChainLateProofRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
open Reentry.Paired Reentry.Paired.Forest Paths
variable {B V S W T : Type} [Fintype B] [DecidableEq B]

structure FilterFold (B V S : Type) [DecidableEq B] where
  key : B → V
  initial : S
  act : S → V → S
  score : (B → ℕ) → S
  price : S → ℚ
  base : score 0 = initial
  update : ∀ h b, score (addOne h b) = act (score h) (key b)

def FilterFold.out (F : FilterFold B V S) (h : B → ℕ) := F.price (F.score h)

def FilterFold.combine (F : FilterFold B V S) (G : FilterFold B W T) :
    FilterFold B (V × W) (S × T) where
  key b := (F.key b,G.key b)
  initial := (F.initial,G.initial)
  act s v := (F.act s.1 v.1,G.act s.2 v.2)
  score h := (F.score h,G.score h)
  price s := F.price s.1 * G.price s.2
  base := by rw [F.base,G.base]
  update h b := by rw [F.update,G.update]

theorem FilterFold.evaluate [DecidableEq V] (F : FilterFold B V S) (w : B → ℚ) (n : ℕ) :
    convolution w F.out n 0 =
      advance (univ.image F.key) (ratesBy w F.key) F.act F.price n F.initial := by
  unfold FilterFold.out
  rw [collapseLabels w F.key F.score F.act F.price F.update,F.base]

def demandFold (s : B → ℕ → Signal) (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) :
    FilterFold B (Test → Bool) (Test → ℕ) where
  key := flagKey s b d
  initial := 0
  act := tick (testLimit j b u d)
  score := clipped (testLimit j b u d) (flagKey s b d)
  price := tallyPrice j b u d
  base := by funext i; simp [clipped,signalTally]
  update := clippedStep _ _

theorem demandEq (s : B → ℕ → Signal) (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) :
    (demandFold s j b u d).out = maskDemand s j b u d := by
  funext h
  simp only [FilterFold.out,demandFold,tallyPrice,maskDemand,verdictEq]

structure RecentMarks where
  current : ℕ
  last : ℕ
  previous : ℕ
  earlier : ℕ
  marked : MarksPaid

def recentState (j : ℕ) (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) : RecentMarks :=
  let b := j-j%4
  ⟨windowCount h r b (j+1),windowCount h r (b-4) b,windowCount h r (b-8) (b-4),
    windowCount h r (b-12) (b-8),marked h f r⟩

def recentUpdate (j : ℕ) (s : RecentMarks) (v : ℕ × ℚ) : RecentMarks :=
  let b := j-j%4
  let inc := fun l u => if l < v.1 ∧ v.1 ≤ u then 1 else 0
  ⟨s.current+inc b (j+1),s.last+inc (b-4) b,s.previous+inc (b-8) (b-4),
    s.earlier+inc (b-12) (b-8),addMark s.marked v.1 v.2⟩

def recentProfile (n j : ℕ) (s : RecentMarks) :=
  let b := j-j%4
  let count := fun l u => ((s.marked.image Prod.fst).filter (fun i => l ≤ 4*i ∧ 4*i < u)).card
  packed n (s.current+s.last+s.previous+if j%4<2 then s.earlier else 0)
    ((if s.current>0 then 1 else 0)+count (b-4) b+count (b-8) (b-4))
    (if j%4=0 then count (b-12) (b-8) else 0)

def recentFold (n j : ℕ) (f : B → ℚ) (r : B → ℕ) (p : Profile) :
    FilterFold B (ℕ × ℚ) RecentMarks where
  key v := (r v,f v)
  initial := ⟨0,0,0,0,∅⟩
  act := recentUpdate j
  score h := recentState j h f r
  price s := if recentProfile n j s = p then 1/waiveMarks s.marked else 0
  base := by simp [recentState,windowCount,signalTally,marked,chargedTypes]
  update h v := by
    simp only [recentState,recentUpdate,windowCount,increment,decide_eq_true_eq,markedStep]

theorem recentRead (n j : ℕ) (p : Profile) (f : B → ℚ) (r : B → ℕ) (h : B → ℕ) :
    (recentFold n j f r p).out h =
      if profileByType n j h f r = p then 1 / waived h f r else 0 := by
  have e : recentProfile n j (recentState j h f r) = profileByType n j h f r := by
    simp only [recentState,recentProfile,profileByType,blockFlags,paidMarks]
    <;> rfl
  change (if recentProfile n j (recentState j h f r) = p then
    1 / waiveMarks (marked h f r) else 0) = _
  rw [e,waiveEq]

local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _

theorem recentPrice (n : ℕ) (p : Profile) :
    (recentFold n j (fun v : Label k j => v.val.fee) (fun v => v.val.stop) p).out =
      profileWeight n p := by
  funext h
  exact recentRead _ _ _ _ _ _

#print axioms recentPrice
#print axioms demandEq
#print axioms FilterFold.evaluate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
open Reentry.Paired Reentry.Paired.Forest Paths Single
open _root_.Alias29.CDF
variable {B : Type} [Fintype B] [DecidableEq B]

theorem idleSlot (s : B → ℕ → Signal) (q : Fin 11 → B → Choice) (n j : ℕ)
    (b : Fin 11) (u : Bool) (w : B → ℚ) (P : (B → ℕ) → ℚ) (hb : ¬4*b.val ≤ j) :
    weightedRest s q n j b.val u w P =
    ∑ d : Mask, weightedRest s q n j (b.val+1) (Reentry.Paired.pending d)
          w (addDemand s j b u P d) := by
  unfold weightedRest
  simp only [← allLabelsSum,unfoldRow s q j b u P,slotByType,if_neg hb,mul_one,sum_mul]
  rw [sum_comm]

variable {S V : Type} [DecidableEq V]

def foldVal (s : B → ℕ → Signal) (q : Fin 11 → B → Choice) (n j t : ℕ)
    (u : Bool) (w : B → ℚ) (F : FilterFold B V S) :=
  weightedRest s q n j t u w F.out

theorem foldEnd (s : B → ℕ → Signal) (q : Fin 11 → B → Choice) (n j : ℕ)
    (u : Bool) (w : B → ℚ) (F : FilterFold B V S) :
    foldVal s q n j 11 u w F =
      advance (univ.image F.key) (ratesBy w F.key) F.act F.price n F.initial := by
  unfold foldVal weightedRest
  have e (h) : restCost s q j 11 u h = 1 := rfl
  simp only [e,mul_one,F.evaluate]

theorem combined (s : B → ℕ → Signal) (j : ℕ) (b : Fin 11)
    (u : Bool) (F : FilterFold B V S) (d : Mask) :
    (F.combine (demandFold s j b u d)).out = addDemand s j b u F.out d := by
  unfold addDemand
  rw [← demandEq]
  rfl

theorem foldNext (s : B → ℕ → Signal) (q : Fin 11 → B → Choice) (n j : ℕ)
    (b : Fin 11) (u : Bool) (w : B → ℚ) (F : FilterFold B V S) :
    foldVal s q n j b.val u w F =
    ∑ d : Mask,
      let G := F.combine (demandFold s j b u d)
      let v := Reentry.Paired.pending d
      if 4*b.val ≤ j then
        avg (fun a : Fin (Paths.radix b.val) => ∑ z : Masks.Mask,
          orientation (fixedMask (j-4*b.val) d) z *
            foldVal s q n j (b.val+1) v (fun y =>
              w y * stripAt b (j-4*b.val) (q b y) a z) G)
      else foldVal s q n j (b.val+1) v w G := by
  by_cases m : 4*b.val ≤ j
  · simp only [foldVal,if_pos m,combined]
    exact rollSlot s q n j b u w F.out m
  · simp only [foldVal,if_neg m,combined]
    exact idleSlot s q n j b u w F.out m

local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _
theorem startFold (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      foldVal (fun v : Label k j => v.val.signals) (fun b v => v.val.rows b)
        n j 0 false (fun v => routeRate x v * v.val.fee)
        (recentFold n j (fun v => v.val.fee) (fun v => v.val.stop) p)) := by
  simp only [foldVal,recentPrice]
  exact rollCensus k hn hj p

#print axioms startFold
#print axioms foldNext
#print axioms foldEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
