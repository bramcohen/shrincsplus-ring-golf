import Uniform2754ChainWarmProofTraceStart
import Uniform2754ChainWarmProofTraceWild
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

def Dominates {α : Type} (a b : SumAt α) :=
  ∀ f : α → ℚ, (∀ x, 0 ≤ f x) → a f ≤ b f

def Guarded (q : ℕ) (a : SumAt Row) :=
  ∀ f : Row → ℚ, (∀ x, Safe q x → 0 ≤ f x) → a (fun x => max 0 (f x)) = a f

theorem guardMixed {q scale : ℕ} {I : Finset Marked} (w : Marked → ℕ)
    (a : ℕ → ℕ) (d : ℕ) (hs : ∀ s ∈ I, Sound s q) :
    Guarded q (rowMass I w d + wild q scale a) := by
  intro f nn
  simp only [Pi.add_apply,rowMass,wild]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [max_eq_right (nn (.inl i) (hs _ hi))]
  apply sum_congr rfl
  intro l _
  rw [max_eq_right (nn (.inr l) trivial)]

theorem chargedNN (P : Shelf) (unit u : ℕ) (b : Fin 11) (l n t j : ℕ) (z : Bool) :
    0 ≤ lanes P unit u b ∅ l n t j z := by
  unfold lanes
  split <;> positivity

def rankAt (P : Shelf) (unit u p : ℕ) (K : PolicyRow) (g : Row → ℚ) : Slot → ℚ
  | .inr _ => 0
  | .inl x => ∑ j ∈ range (x.live+x.arrivals+1),
      let a := lanes P unit u (index p) ∅ x.live x.arrivals x.late j
      a false * g (chooseRow K p (x.next j 0)) + a true * g (chooseRow K p (x.next j 1))

theorem rankAtNN (P : Shelf) (unit u p : ℕ) (K : PolicyRow) (g : Row → ℚ)
    (nn : ∀ r, 0 ≤ g r) (x : Slot) : 0 ≤ rankAt P unit u p K g x := by
  cases x with
  | inr _ => exact le_rfl
  | inl _ =>
    rw [rankAt]
    exact sum_nonneg fun j _ => add_nonneg
      (mul_nonneg (chargedNN ..) (nn _)) (mul_nonneg (chargedNN ..) (nn _))

theorem completed (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow)
    (I : Finset Marked) (w : Marked → ℕ) (d : ℕ) (J : Finset Key) (v : Key → ℕ) (e : ℕ)
    (T : SumAt Row) (guard : Guarded q T)
    (age : Dominates (arrive u k q p (rowMass I w d)) (keyMass J v e))
    (price : Dominates (rank k q (lanes P unit u) K p (keyMass J v e)) T) :
    Below q (push u k q (lanes P unit u) K p (rowMass I w d)) T := by
  intro f nn
  let g := fun x => max 0 (f x)
  have ng : ∀ r, 0 ≤ g r := fun r => le_max_left ..
  have ag := age _ (rankAtNN P unit u p K g ng)
  have a : push u k q (lanes P unit u) K p (rowMass I w d) g ≤
      rank k q (lanes P unit u) K p (keyMass J v e) g := ag
  have h := a.trans (price g ng)
  rw [show T g = T f from guard f nn] at h
  refine le_trans ?_ h
  simp only [push,rank,arrive,rowMass,planned,dualScan,scan]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := currentPos u (index p)
  iterate 5
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  split
  · apply sum_le_sum
    intro j _
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right ..) (chargedNN ..))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (chargedNN ..))
  exact le_rfl

#print axioms completed
