import Uniform2754IncompleteD1ProfileRows
import Uniform2754IncompleteD1ProfileSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout
open _root_.Uniform2754.SideEval.Wide (digit)
variable {i : Fin 28} {j : Fin 44} {k : Fin 3}

abbrev History (i : Fin 28) (j : Fin 44) (k : Fin 3) := Layout.Row j k (Nat.succ_pos i.val)

theorem partitionBound {β : Type} [Fintype β] (mass fee : β → ℚ) (nnMass : ∀ a, 0 ≤ mass a)
    {α : Type} [DecidableEq α] (s : Finset α) (cost : α → ℕ) (v : α → RateCounts)
    (q w : ℕ) (scale : ℚ) (hs : 0 ≤ scale)
    (size : ∀ a ∈ s, countSize (v a) ≤ q)
    (room : (1 + ∑ a ∈ s, cost a) * 9^q < 2^w)
    (place : β → α) (inside : ∀ a, place a ∈ s)
    (weight : ∀ b ∈ s, (∑ a ∈ univ.filter (fun a => place a = b), mass a) *
      scale ≤ (cost b : ℚ))
    (d : ℕ) (fit : ∀ a, fee a ≤ (v (place a)).vector d) :
    (∑ a, mass a * fee a) * scale ≤
      (d.factorial : ℚ) * digit w d (profileSum s cost v w) := by
  rw [←sumEncoded s cost v _ w size room]
  rw [←sum_fiberwise_of_maps_to (g:=place) (t:=s) (fun a _ => inside a),sum_mul]
  apply sum_le_sum
  intro b hb
  have nn : 0 ≤ (v b).vector d := by
    have bound := (Nat.pow_le_pow_right (by decide : 0 < 9) (size b hb)).trans_lt
      (show 9^q < 2^w by rw [add_mul,one_mul] at room; omega)
    rw [(profileEncoded w (v b) bound).value]
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight b hb) nn)
  conv_rhs => rw [mul_right_comm, sum_mul]
  apply mul_le_mul_of_nonneg_right _ hs
  apply sum_le_sum
  intro a ha
  have h := fit a
  rw [(mem_filter.mp ha).2] at h
  exact mul_le_mul_of_nonneg_left h (nnMass a)

/-- Histories assigned to the same index can share any profile bounding their charges. -/
theorem historyBound {α : Type} [DecidableEq α] (s : Finset α) (cost : α → ℕ) (v : α → RateCounts)
    (w : ℕ) (scale : ℚ) (hs : 0 ≤ scale)
    (size : ∀ a ∈ s, countSize (v a) ≤ i.val+1)
    (room : (1 + ∑ a ∈ s, cost a) * 9^(i.val+1) < 2^w)
    (place : History i j k → α) (inside : ∀ a, place a ∈ s)
    (weight : ∀ b ∈ s, (∑ a ∈ univ.filter (fun a => place a = b), historyMass a) *
      scale ≤ (cost b : ℚ))
    (d : ℕ) (fit : ∀ a, (historyProfile a).vector d ≤ (v (place a)).vector d) :
    (moments j k i d : ℚ) * scale ≤
      (d.factorial : ℚ) * digit w d (profileSum s cost v w) * rateScale k j ^ d := by
  rw [historyMoment,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (scalePositive k j).le d)
  exact partitionBound (β:=History i j k) historyMass (fun a => (historyProfile a).vector d)
    (fun a => div_nonneg (weightNN a.2.val) (by positivity)) s cost v _ w scale hs
    size room place inside weight d fit

#print axioms historyBound
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
