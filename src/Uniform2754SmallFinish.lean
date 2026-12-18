import Uniform2754SmallReceipt
namespace Uniform2754.Small
open Finset Short2755.Primary.RootGame.Alias29
open Reentry
open ChainBins ChainBins.Group Paired.ChainHistory Contacts Batch
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H]

theorem terminal_mean (g : H → Paired.Status) (i : ℕ) :
    endCost (tightPrice g) (Fintype.card H) (count g) unitScale i / unitScale ≤
    tightPrice g false := by
  have h : 0 ≤ tightPrice g false := ticketPositive g false
  have c : 0 < unitScale := scalePos
  unfold endCost
  split
  · rw [mul_div_cancel_right₀ _ c.ne']
  · rw [quoteClosed h c]
    split
    · linarith
    · apply sub_le_self
      apply div_nonneg (by positivity)
      linarith

/-- These are scalar numerical inputs, indexed only by block, follower count
and the total count in H and W. The remaining geometric inequality is Cover. -/
structure ScalarData (q u : ℕ) (d : ℚ) (T : ℕ → ℕ → ℚ)
    (rad : ℕ → ℕ → ℕ → ℚ) : Prop where
  hd : 1 ≤ d
  rate : ∀ b < 11, 0 ≤ rFee u b
  pos : ∀ b ≤ 11, ∀ k ≤ q, 0 ≤ T b k
  nz : ∀ b < 11, ∀ k ≤ q, ∀ i, 0 ≤ rad b k i
  price : ∀ b < 11, ∀ k ≤ q, ∀ j ≤ q-k,
    selected (rFee u b) 4 (q-k) j (rad b k) ≤ T b k*d^j

theorem scalar_receipt {u : ℕ} {d : ℚ} {T : ℕ → ℕ → ℚ}
    {rad : ℕ → ℕ → ℕ → ℚ} (data : ScalarData (Fintype.card H) u d T rad)
    (cover : ∀ b < 11, ∀ s : H → Kind, valid b s → ∀ i, i ≤ 65 →
      Cover u b s (scalarTable d (T (b+1))) i
        (waived (rad b (size s .center)) (fee d s)))
    (last : ∀ g : H → Paired.Status, tightPrice g false ≤
      T 11 (count g) * d^((cohort g .fresh).card+(cohort g .older).card)) :
    Receipt (H:=H) u (fun b => scalarTable d (T b)) where
  nz b hb := scalar_nonneg data.hd (data.pos b hb)
  step b hb := scalar_step u b (rad b) data.hd (data.rate b hb)
    (scalar_symm _ _) (scalar_nonneg data.hd (data.pos (b+1) hb))
    (data.nz b hb) (data.price b hb) (cover b hb)
  last g i _ := by
    apply (terminal_mean g i).trans
    let s := fun j => kind 11 (g j)
    have hk : count g ≤ Fintype.card H := card_le_univ _
    exact terminal data.hd (data.pos 11 le_rfl _ hk) (size s .one) (size s .two)
      (size s .fresh) (size s .older) (last g)

#print axioms scalar_receipt
end
end Uniform2754.Small
