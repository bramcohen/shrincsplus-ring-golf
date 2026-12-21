import Uniform2754OrderedSchedule
import Uniform2754HighSourceSlots

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

/-- The incoming mass is charged once for a tail, even when many subsets
of the same activation set witness that tail. -/
theorem activation_mass {Ω α : Type} [Fintype Ω] [DecidableEq α]
    (A : Ω → Prop) (live : Ω → Finset α) (s : Finset α) (r : ℕ)
    (rate : α → ℚ) (M μ : ℚ) (hm : 0 ≤ M) (hn : ∀ i, 0 ≤ rate i)
    (hs : ∑ i ∈ s, rate i ≤ μ)
    (tail : ∀ x, A x → live x ⊆ s ∧ r ≤ (live x).card)
    (hits : ∀ t ∈ s.powersetCard r,
      probability (fun x => A x ∧ t ⊆ live x) ≤ M * ∏ i ∈ t, rate i) :
    probability A ≤ M * (μ^r / r.factorial) := by
  refine le_trans (bucketUnion A (s.powersetCard r)
    (fun t x => A x ∧ t ⊆ live x) _ ?_ hits) ?_
  · intro x h
    obtain ⟨sub,count⟩ := tail x h
    obtain ⟨t,ht,eq⟩ := exists_subset_card_eq count
    exact ⟨t,mem_powersetCard.mpr ⟨ht.trans sub,eq⟩,h,ht⟩
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  refine (subsetFactorial s rate hn r).trans ?_
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun i _ => hn i) hs _) (by positivity)

theorem discard_of_tail (S : Schedule) (k : Fin 3) (n j : ℕ) (m : Fin 9)
    (i : Slot (batchOf j)) (live : Ticket × Bucket n → Finset (Fin n))
    (s : Finset (Fin n)) (r : ℕ) (rate : Fin n → ℚ) (M μ : ℚ)
    (hm : 0 ≤ M) (hn : ∀ a, 0 ≤ rate a) (hs : ∑ a ∈ s, rate a ≤ μ)
    (tail : ∀ x : Ticket × Bucket n, S k n (batchOf j) i x.1 x.2 →
      live x ⊆ s ∧ r ≤ (live x).card)
    (hits : ∀ t ∈ s.powersetCard r,
      probability (fun x : Ticket × Bucket n =>
        S k n (batchOf j) i x.1 x.2 ∧ t ⊆ live x) ≤ M * ∏ a ∈ t, rate a)
    (small : M * (μ^r / r.factorial) ≤ epsilon (batchOf j,k.val,n))
    (y : Ticket) (b : Bucket n) (h : S k n (batchOf j) i y b) : discard S k n j m y b := by
  refine ⟨i,?_,h⟩
  have e := (activation_mass (fun x : Ticket × Bucket n =>
    S k n (batchOf j) i x.1 x.2) live s r rate M μ hm hn hs tail hits).trans small
  rw [probability,avgProd] at e
  exact e

#print axioms discard_of_tail
end
end Uniform2754.PriceBridge.OrderedReserve
