import Uniform2752SecurityInputsFold
import Uniform2752InteriorBandRoute

/-! The frozen band allocation uses the same single balance as the
original fold. This version accepts the band route's joint estimate at
the revised cap without changing the retained or late quantities.
The sieve grid enters the schedule argument through the average bound
`hX`. The conversion to ticks and the final balance use only numbers. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

namespace InteriorFold.Bands

theorem balance :
    (106402/100 : ℚ) + 25033/10 + 1144 = 471132/100 ∧
    (471132/100 : ℚ) ≤ 47115/10 := by norm_num

theorem balance_of_caps {F J L : ℚ}
    (hF : F ≤ 106402/100) (hJ : J ≤ 25033/10) (hL : L ≤ 1144) :
    F + J + L ≤ 47115/10 :=
  (add_le_add (add_le_add hF hJ) hL).trans (balance.1.le.trans balance.2)

theorem joint_cap
    (ticks : 2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 25033/10 :=
  (grid_bound ticks).trans (by norm_num)

#print axioms balance_of_caps
#print axioms joint_cap
end InteriorFold.Bands

namespace SecurityInputsNarrow

variable [Fact (_root_.Uniform2754.ChainDetailed.Product.RankStepHoldsNarrow
  _root_.Uniform2754.ChainDetailed.Product.SharedEBank.sharedEBank)]

/-- The security inputs with caps F ≤ 1064.02, J ≤ 2503.3 and L ≤ 1144.
Use `InteriorFold.Bands.joint_cap` on the selected grid's tick bound for
the joint premise. -/
theorem security_inputs_bands
    (R : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → External.Strong2754P.Reader2752 a Q)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.images2752 .keygen sk))
    (Rp : Fin 3 → ℕ → ℚ)
    (hR : ∀ (k : Fin 3) (i : ℕ), live k i → 46 ≤ i + 1 →
      prob (i+1) (fun a r => Event.regular k a r) ≤ Rp k (i+1))
    (h16 : sweepSum Rp 0 ≤ 1199707) (h32 : sweepSum Rp 1 ≤ 4037459)
    (h64 : sweepSum Rp 2 ≤ 47150)
    (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
    (B₁ B₂ : (k : Fin 3) → (n : ℕ) → Ticket → Fin n → Finset Ticket)
    (B₃ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 10 → Fin n → Finset Ticket)
    (B₄ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 11 → Fin n → Finset Ticket)
    (h₁ : ∀ k n r l, ((B₁ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)))
    (h₂ : ∀ k n r l, ((B₂ k n r l).card : ℚ) ≤
      Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))))
    (h₃ : ∀ k n r b l, ((B₃ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (h₄ : ∀ k n r b l, ((B₄ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ k n a r, ¬ A k n a r →
      34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨
      19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨
      ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card)
    (rest : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r) else 0)
        ≤ 390189042)
    (hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)
      else 0) ≤ 9286386)
    (hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
      else 0) ≤ 114961936)
    {F J L : ℚ}
    (retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ F + 123/1000)
    (joint : Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ J)
    (late : Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ L)
    (hF : F ≤ 106402/100) (hJ : J ≤ 25033/10) (hL : L ≤ 1144) :
    _root_.Alias29.U2752.images2752.Security :=
  External.Strong2754P.Narrow.security_images2752_rankStep R
    (Ordinary2754.Triple.Repair.Lag.Physical.hM1_of_balance
      ({ scale := 5713/4002, pad := 0, budget := 0, linCap := 0, heavyCap := 0 } : Ledger2752.Sheet)
      rfl retain joint late (InteriorFold.Bands.balance_of_caps hF hJ hL))
    (HeavyBillParts.hH1_of_inputs Rp hR h16 h32 h64 A B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ cover rest hm hf)
    hkg

#print axioms security_inputs_bands

end SecurityInputsNarrow
end
end Short2755.Primary.RootGame.Alias29.Reentry
