import Uniform2754ChainLateProofGates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {B V S I : Type} [Fintype B] [DecidableEq B] [DecidableEq V]

def ratesBy (w : B → ℚ) (key : B → V) (v : V) :=
  ∑ b ∈ univ.filter (fun b => key b = v), w b

def advance (menu : Finset V) (w : V → ℚ) (act : S → V → S) (price : S → ℚ) :
    ℕ → S → ℚ
  | 0,s => price s
  | n+1,s => ∑ v ∈ menu, w v * advance menu w act price n (act s v)

theorem collapseLabels (w : B → ℚ) (key : B → V)
    (score : (B → ℕ) → S) (act : S → V → S) (price : S → ℚ)
    (step : ∀ h b, score (addOne h b) = act (score h) (key b)) (m : ℕ) (h : B → ℕ) :
    convolution w (fun h => price (score h)) m h =
      advance (univ.image key) (ratesBy w key) act price m (score h) := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [convolution,advance]
    simp_rw [ih,step]
    rw [← sum_fiberwise_of_maps_to (fun i a => mem_image_of_mem key a)
      (fun i => w i * advance (univ.image key) (ratesBy w key) act price m (act (score h) (key i)))]
    apply sum_congr rfl
    intro v _
    rw [ratesBy,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]

def clipped (limit : I → ℕ) (flags : B → I → Bool) (h : B → ℕ) (i : I) :=
  min (limit i) (signalTally h (fun b => flags b i))

def tick (limit : I → ℕ) (s : I → ℕ) (v : I → Bool) (i : I) :=
  min (limit i) (s i + if v i then 1 else 0)

theorem increment (h : B → ℕ) (b : B) (f : B → Bool) :
    signalTally (addOne h b) f = signalTally h f + if f b then 1 else 0 := by
  have e (v : B) :
      (if f v then addOne h b v else 0) =
      (if f v then h v else 0) + (if b=v then (if f b then 1 else 0) else 0) := by
    by_cases a : b=v
    · subst v;cases l : f b <;> simp [addOne]
    · simp [addOne,a]
  unfold signalTally
  simp_rw [e]
  rw [sum_add_distrib]
  simp

theorem clippedStep (limit : I → ℕ) (flags : B → I → Bool) (h : B → ℕ) (b : B) :
    clipped limit flags (addOne h b) = tick limit (clipped limit flags h) (flags b) := by
  funext i
  simp only [clipped,tick,increment]
  omega

theorem smallTable [Fintype I] (w : B → ℚ) (limit : I → ℕ) (flags : B → I → Bool)
    (P : (I → ℕ) → ℚ) (m : ℕ) :
    convolution w (fun h => P (clipped limit flags h)) m 0 =
      advance (univ.image flags) (ratesBy w flags) (tick limit) P m 0 := by
  rw [collapseLabels w flags _ (tick limit) P (clippedStep limit flags)]
  have e : clipped limit flags 0 = 0 := by funext i;simp [clipped,signalTally]
  rw [e]

#print axioms smallTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths
variable {B : Type} [Fintype B] [DecidableEq B]

inductive Test where
  | active
  | direct (i : Fin 4)
  | pair (i : Fin 4) (o : Bool)
  | stopped (i : Fin 4)
  deriving DecidableEq, Fintype

def testLimit (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) : Test → ℕ
  | .active => (needMask u d).card*2
  | .direct i => if 4*b.val+i.val < j then 1 else 0
  | .pair i _ => if i ∈ needMask u d then 1 else 0
  | .stopped i => capacity j b u d i + 1

def flagKey (s : B → ℕ → Signal) (b : Fin 11) (d : Mask) (v : B) : Test → Bool
  | .active => (s v (4*b.val)).active
  | .direct i => if i ∈ d then (s v (4*b.val+i.val)).sib else (s v (4*b.val+i.val)).direct
  | .pair i o => (s v (4*b.val+i.val)).pair o
  | .stopped i => (s v (4*b.val+i.val)).ending

def verdict (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) (c : Test → ℕ) :=
  (∀ i ∈ d, 4*b.val+i.val < j) ∧
  (∀ i : Fin 4, 4*b.val+i.val < j → i ∉ d → 0 < c (.direct i)) ∧
  (∀ i ∈ d, ¬ 0 < c (.direct i)) ∧
  (needMask u d).card*2 ≤ c .active ∧
  (∀ i ∈ needMask u d, 0 < 4*b.val+i.val ∧ ∀ o, 0 < c (.pair i o)) ∧
  (∀ i : Fin 4, c (.stopped i) ≤ capacity j b u d i)

theorem verdictEq (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask)
    (s : B → ℕ → Signal) (h : B → ℕ) :
    verdict j b u d (clipped (testLimit j b u d) (flagKey s b d) h) ↔
      trafficOK (fun t => readTraffic h (fun v => s v t)) j b u d := by
  let c := clipped (testLimit j b u d) (flagKey s b d) h
  have dir (i : Fin 4) (a : 4*b.val+i.val < j) (m : i ∉ d) :
      0 < c (.direct i) ↔ (readTraffic h (fun v => s v (4*b.val+i.val))).single := by
    simp [c,clipped,testLimit,flagKey,a,m,readTraffic]
  have neg (i : Fin 4) (a : 4*b.val+i.val < j) (m : i ∈ d) :
      0 < c (.direct i) ↔ (readTraffic h (fun v => s v (4*b.val+i.val))).sibling := by
    simp [c,clipped,testLimit,flagKey,a,m,readTraffic]
  have pair (i : Fin 4) (m : i ∈ needMask u d) (o : Bool) :
      0 < c (.pair i o) ↔ (readTraffic h (fun v => s v (4*b.val+i.val))).pair o := by
    simp [c,clipped,testLimit,flagKey,m,readTraffic]
  have stop (i : Fin 4) : c (.stopped i) ≤ capacity j b u d i ↔
      (readTraffic h (fun v => s v (4*b.val+i.val))).stops ≤ capacity j b u d i := by
    simp only [c,clipped,testLimit,flagKey,readTraffic]
    omega
  constructor
  · rintro ⟨lt,yes,no,active,pairs,ends⟩
    exact ⟨lt,fun i a m => (dir i a m).mp (yes i a m),
      fun i m h => no i m ((neg i (lt i m) m).mpr h), le_trans active (min_le_right _ _),
      fun i m => ⟨(pairs i m).1,fun o => (pair i m o).mp ((pairs i m).2 o)⟩,
      fun i => (stop i).mp (ends i)⟩
  · rintro ⟨lt,yes,no,active,pairs,ends⟩
    exact ⟨lt,fun i a m => (dir i a m).mpr (yes i a m),
      fun i m h => no i m ((neg i (lt i m) m).mp h),le_min le_rfl active,
      fun i m => ⟨(pairs i m).1,fun o => (pair i m o).mpr ((pairs i m).2 o)⟩,
      fun i => (stop i).mpr (ends i)⟩

#print axioms verdictEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
