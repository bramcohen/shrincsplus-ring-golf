import Uniform2754OrderedStartPooled
import Uniform2754OrderedStartLoss

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Batch OrderedViews
open _root_.Uniform2754.PriceBridge.Deep.Start.Ordered
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start.Pooled

def selected (k : Fin 3) (n : ℕ) : Ticket → Bucket n → Prop :=
  selectedEvent k (cells k n) (fun _ y b => ¬ overflow k boundaries y b)

def mass {n : ℕ} (P : Ticket → Bucket n → Prop) :=
  avg (fun y => probability (P y))

theorem pooledMass (k : Fin 3) (n : ℕ) :
    (∑ z ∈ cells k n, commonPrice k n * kept k n z) =
      commonPrice k n * (Load.unitCap k * mass (selected k n)) := by
  rw [← mul_sum]
  exact congrArg (commonPrice k n * ·)
    (jointCost k (n := n) (cells k n) (fun _ y b => ¬ overflow k boundaries y b))

/-- The dropped event need not encode a winning cell. This lets us charge a
single bound for discarded prefix states even when the cell is still unknown. -/
theorem remove {n : ℕ} (P D : Ticket → Bucket n → Prop) :
    mass P ≤ mass (fun y b => P y b ∧ ¬ D y b) + mass D := by
  unfold mass
  rw [← avgPlus]
  apply avgMono
  intro y
  unfold probability
  rw [← avgPlus]
  apply avgMono
  intro b
  by_cases h : D y b <;> by_cases p : P y b <;> simp [Masks.ind,h,p]

def retained (k : Fin 3) (n : ℕ) (D : Ticket → Bucket n → Prop) :=
  commonPrice k n * (Load.unitCap k * mass (fun y b => selected k n y b ∧ ¬ D y b))

theorem dropBound (D : Fin 3 → (n : ℕ) → Ticket → Bucket n → Prop)
    (bound : ∀ k, ∀ n ∈ loads, mass (D k n) ≤ (omitted k.val n : ℚ) / 2^256) :
    ordinary ≤ (∑ k, ∑ n ∈ loads, retained k n (D k n)) + omittedFee := by
  unfold ordinary omittedFee
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  unfold retained
  rw [pooledMass, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((remove _ _).trans (add_le_add le_rfl (bound k n hn)))
      (Load.capPos k)) ?_
  unfold commonPrice Load.common
  positivity

/-- Recombine a cover proved one width and load at a time. The pair of
labels of each product is fixed before summing, so it contributes once. -/
theorem decompose {ι : Type} (I : Finset ι) (width : ι → Fin 3) (load : ι → ℕ)
    (X Y : ι → ℚ) (D : Fin 3 → (n : ℕ) → Ticket → Bucket n → Prop)
    (range : ∀ i ∈ I, load i ∈ loads)
    (bound : ∀ k, ∀ n ∈ loads, mass (D k n) ≤ (omitted k.val n : ℚ) / 2^256)
    (localCover : ∀ k, ∀ n ∈ loads, retained k n (D k n) ≤
      ∑ i ∈ I, if width i = k then (if load i = n then X i * Y i else 0) else 0) :
    ordinary ≤ (∑ i ∈ I, X i * Y i) + omittedFee := by
  refine (dropBound D bound).trans (add_le_add ?_ le_rfl)
  refine (sum_le_sum fun k _ => sum_le_sum fun n hn => localCover k n hn).trans ?_
  have inner (k : Fin 3) :
      (∑ n ∈ loads, ∑ i ∈ I,
        if width i = k then (if load i = n then X i * Y i else 0) else 0) =
      ∑ i ∈ I, if width i = k then X i * Y i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : width i = k <;> simp [h,range i hi]
  simp_rw [inner]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i _ => by simp)

#print axioms dropBound
#print axioms decompose
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
