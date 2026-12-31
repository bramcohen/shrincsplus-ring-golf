import Uniform2752FinalPProductRankCertK_0_0
import Uniform2752FinalPProductRankCertK_1_0
import Uniform2752FinalPProductRankCertK_1_1
import Uniform2752FinalPProductRankCertK_1_2
import Uniform2752FinalPProductRankCertK_1_3
import Uniform2752FinalPProductRankCertK_1_4
import Uniform2752FinalPProductRankCertK_2_0
import Uniform2752FinalPProductRankCertK_2_1
import Uniform2752FinalPProductRankCertK_2_2
import Uniform2752FinalPProductRankCertK_2_3
import Uniform2752FinalPProductRankCertK_2_4
import Uniform2752FinalPProductRankCertK_4_0
import Uniform2752FinalPProductRankCertK_4_1
import Uniform2752FinalPProductRankCertK_4_2
import Uniform2752FinalPProductRankCertK_4_3
import Uniform2752FinalPProductRankCertK_4_4
import Uniform2752FinalPProductRankCertK_5_0
import Uniform2752FinalPProductRankCertK_5_1
import Uniform2752FinalPProductRankCertK_5_2
import Uniform2752FinalPProductRankCertK_5_3
import Uniform2752FinalPProductRankCertK_5_4
import Uniform2752FinalPProductRankBridge10
import Uniform2752SecurityInputsNarrow
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product
open Uniform2754.ChainDetailed.Product.SharedEBank
theorem RankCert.fullSlicesHold : RankCert.FullSlicesHold := by
 intro q hq
 unfold RankCert.fullSlices at hq
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_0_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_1
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_2
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_3
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_4
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_1
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_2
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_3
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_4
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_1
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_2
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_3
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_4
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_1
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_2
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_3
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_4
 exact (List.not_mem_nil hq).elim
instance rankStepHoldsNarrow_fact : Fact (RankStepHoldsNarrow sharedEBank) :=
 ⟨rankStepHoldsNarrow_of_slices RankCert.fullSlicesHold⟩
#print axioms RankCert.fullSlicesHold
end Uniform2754.ChainDetailed.Product
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace SecurityInputsNarrow
theorem security_inputs_certified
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
  (hF : F ≤ 15335/10) (hJ : J ≤ 2034) (hL : L ≤ 1144) :
  _root_.Alias29.U2752.images2752.Security :=
 security_inputs R hkg Rp hR h16 h32 h64 A B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ cover rest hm hf retain joint late hF hJ hL
#print axioms security_inputs_certified
end SecurityInputsNarrow
end
end Short2755.Primary.RootGame.Alias29.Reentry
