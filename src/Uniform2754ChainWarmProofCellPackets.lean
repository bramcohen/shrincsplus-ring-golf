import Uniform2754ChainWarmProofPooledPackets
import Uniform2754ChainWarmProofInteger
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
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

open BatchMenu.Join
namespace Billed

theorem cellMono {q : ℕ} {L I R J F G F' G' : ℕ → ℕ → ℕ}
    (x : ∀ d ≤ q, ∀ h ≤ d, L d h ≠ 0 → F d h ≤ F' d h)
    (y : ∀ e ≤ q, ∀ j ≤ e, R e j ≠ 0 → G e j ≤ G' e j) (i : ℕ) :
    integerCell q L I R J F G i ≤ integerCell q L I R J F' G' i := by
  simp only [integerCell,loopEq,raiseTicket]
  apply sum_le_sum
  intro d hd
  rw [mem_range] at hd
  apply sum_le_sum
  intro h hh
  rw [mem_range] at hh
  apply sum_le_sum
  intro e he
  rw [mem_range] at he
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  split
  · by_cases l : L d h = 0
    · simp [l]
    by_cases r : R e j = 0
    · simp [r]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (x d (by omega) h (by omega) l)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (y e (by omega) j (by omega) r)))
  exact le_rfl

theorem sharedBound {q : ℕ} {d : Fin 4} {count lim : ℕ} {m w : Mask} (b : Region) (s r i : ℕ)
    (valid : m ∈ Bands.first d) (live : lim ≤ q)
    {F G : ℕ → ℕ → ℕ}
    (front : ∀ n ≤ q, b.left n → ∀ j ≤ n, ∀ p v, v ∈ Bands.first p →
      (if 13 ≤ q ∧ b.high then v.card = m.card else p = d ∧ v = m) →
      initialRows q p count v b.high n 0 j ≤ F n j)
    (rear : ∀ n ≤ q, b.right n → s+r ≤ n → ∀ j ≤ n, ∀ h v, PhysicalSum.ChainRim.PackedRow.MenuDP.allowed q (h,v) →
      (if 13 ≤ q ∧ (b.high ∨ 4 ≤ s) then lastKey (h,v) = lastKey (lateClass w lim,w)
       else h = lateClass w lim ∧ v = w) →
      finalRows q h v b.high n 0 j ≤ G n j) :
    |((sharedRaw.expand.P q d count m b r) * (sharedRaw.expand.T q d lim w b s r)).coeff i| ≤
    (integerCell q (leftWeight b r) (fun u k => (q+1)*u+(k-r))
      (rightWeight b s r) (fun e k => (q+1)*(e-s-r)+k) F
      (fun e j => (e.choose s * 4^s) * G e j) i : ℚ) /
      (PhysicalSum.ChainRim.PackedRow.MenuDP.factor q 0 * PhysicalSum.ChainRim.PackedRow.MenuDP.factor q s) := by
  rw [sharedCell]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (factorOk ..).le (factorOk ..).le)
  apply Nat.cast_le.mpr
  apply cellMono
  · intro n hn j hj pos
    have b₁ : b.left n := by by_contra h; simp [leftWeight,h] at pos
    exact Grouped.initial valid (front n hn b₁ j hj)
  intro n hn j hj pos
  have b₂ : b.right n ∧ s+r ≤ n := by by_contra h; rw [rightWeight,if_neg h] at pos; contradiction
  have good : PhysicalSum.ChainRim.PackedRow.MenuDP.allowed q (lateClass w lim,w) := by
    by_cases x : isolated w
    · simp [PhysicalSum.ChainRim.PackedRow.MenuDP.allowed,lateClass,x] <;> omega
    simp [PhysicalSum.ChainRim.PackedRow.MenuDP.allowed,lateClass,x]
  exact Grouped.final good (rear n hn b₂.1 b₂.2 j hj)

#print axioms sharedBound
