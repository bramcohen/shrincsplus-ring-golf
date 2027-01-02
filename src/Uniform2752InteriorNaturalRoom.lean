import Uniform2752InteriorJointMenu
import Uniform2752InteriorJointPool

/-! Live cases and integer budgets. See JointNaturalRoom2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Sieve.Large Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open Uniform2752InteriorBandSieveUpperRef (smallLoop small)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def LiveChecks (f : Kernel) : Prop :=
  ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
    ∀ c ∈ cases selected k q, (∃ a r, caseMass k q lo hi c a r ≠ 0) →
      ∃ v : Bucket q → Ticket → ℕ, Nonempty (SourceCheck (varyingSource k q lo hi v) c f)

def BookTests (f : Kernel) : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 →
    257 * pairY f k q ≤ 256 * pairY bookKernel k q

theorem pairCost (f : Kernel) (k : Fin 3) (q : ℕ) :
    (∑ c ∈ cases selected k q, kernelCost f k q c) =
      (pairY f k q : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200) := by
  simp only [pairY, Nat.cast_sum, Finset.sum_div, kernelCost]

theorem priceIff (f : Kernel) (k : Fin 3) (q : ℕ) :
    handoff * (∑ c ∈ cases selected k q, kernelCost f k q c) ≤ capacity k q ↔
      257 * pairY f k q ≤ 256 * pairY bookKernel k q := by
  have hd : (0 : ℚ) < (16 * 2^k.val : ℚ)^q * 2^200 := by positivity
  rw [capacity, pairCost, pairCost, ← mul_div_assoc, div_le_div_iff_of_pos_right hd,
    handoff, div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm _ (256 : ℚ)]
  norm_cast

theorem roomOfLive {f : Kernel} (checks : LiveChecks f) (price : BookTests f) : Room := by
  intro k q lo hi
  let s := caseMass k q lo hi
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact caseCover lo hi a r hE.1 hE.2
    · exact sum_nonneg fun c _ => casePositive lo hi c a r
  refine h.trans (le_trans ?_ ((priceIff f k q).mpr (price k q lo hi)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  by_cases live : ∃ a r, s c a r ≠ 0
  · obtain ⟨v,⟨cert⟩⟩ := checks k q lo hi c hc live
    refine le_trans ?_ cert.bound
    exact avgMono fun a => avgMono fun r => caseBound lo hi v c a r
  · have hz : ∀ a r, s c a r = 0 := fun a r => by
      by_contra hne
      exact live ⟨a,r,hne⟩
    simp only [avg, hz, sum_const_zero, zero_div]
    unfold handoff kernelCost
    positivity

theorem pooledOfLive {f : Kernel} (checks : LiveChecks f) (price : BookTests f) :
    Sound bookKernel pooled :=
  pooledSound (roomOfLive checks price)

theorem jointOfLive {f : Kernel} (checks : LiveChecks f) (price : BookTests f) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 :=
  jointOfRoom (roomOfLive checks price)

#print axioms pairCost
#print axioms priceIff
#print axioms roomOfLive
#print axioms pooledOfLive
#print axioms jointOfLive
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
