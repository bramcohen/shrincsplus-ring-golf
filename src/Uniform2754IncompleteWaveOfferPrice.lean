import Uniform2754IncompleteWaveOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Row)
variable {B : ℕ} {s L : Finset (Fin n)}

def multiplier (A : Row t) (B : ℕ) (D : Fin n → Option Spot) (s L : Finset (Fin n)) :=
  ∑ u ∈ marksFor s, labelFactor A.roots B (t+11) D u * unitPrice A B u s L

theorem multiplierNN (A : Row t) (B : ℕ) (D : Fin n → Option Spot) (s L : Finset (Fin n)) :
    0 ≤ multiplier A B D s L := by
  apply sum_nonneg
  intro u _
  unfold labelFactor markWeight labelPrice unitPrice
  positivity

namespace Offer
variable (o : Offer n)

def amount (s : Finset (Fin n)) :=
  turnsFee s o.e * probability o.test * (o.weight : ℚ)

theorem rawBound (A : Row t) (D : Fin n → Option Spot) (ok : o.Valid B s L)
    (sub : L ⊆ s) (ht : t+11 ≤ B) (hi : n ≤ 28) (mono : ∀ r, Monotone (A.roots.up r))
    (c : Checks A.roots) :
    o.raw A B s D ≤ multiplier A B D s L * o.amount s := by
  have none : (∅ : Finset (Fin n)) ∉ pairs s := by simp [pairs]
  rw [raw,show 1 + ∑ u ∈ pairs s, separated A.roots B (t+11) D o.e u =
      ∑ u ∈ marksFor s, separated A.roots B (t+11) D o.e u by
        rw [marksFor,sum_insert none]; simp [separated],mul_sum,sum_mul,sum_mul,
      multiplier,sum_mul]
  apply sum_le_sum
  intro u hu
  have ne : u.card ≠ 1 := by
    rcases mem_insert.mp hu with rfl | m
    · simp
    have := (mem_filter.mp m).2
    omega
  have small : u.card ≤ 28 := (show u.card ≤ n by simpa using card_le_univ u).trans hi
  have price := priceBound A ht (mono u.card) c small ne sub ok.late
  have nn : 0 ≤ labelFactor A.roots B (t+11) D u * probability o.test * (o.weight : ℚ) :=
    mul_nonneg (mul_nonneg (by unfold labelFactor markWeight labelPrice; positivity)
      (probNN _)) (by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right price nn).trans_eq ?_)
  · unfold separated labelFactor markWeight
    ring
  unfold amount
  ring

#print axioms rawBound
end Offer
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
