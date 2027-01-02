import Uniform2754ChainWarmProofTraceRootFast
import Uniform2754ChainWarmProofTraceLimited
import Uniform2754ChainWarmProofTraceAgeLink
import Uniform2754ChainWarmProofTraceCube16B1
import Uniform2754ChainWarmProofTraceCube32B1
import Uniform2754ChainWarmProofTraceCube64B1
import Uniform2754ChainWarmProofTraceCube16B7
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)
open Wide.History2754.Draws
noncomputable section
set_option exponentiation.threshold 65536
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
section
namespace Bulk.Capped
open Forward.RoundedRates
open GridInvoice (bill WidthPolicy Values)

structure Supply where
  states : Finset Marked
  kept : Fin 3 → Marked → ℕ
  wild : Fin 3 → ℕ → ℕ
  fees : Forward.Row → ℚ

structure Covers (S : Trio) (q : ℕ) (g : Supply) : Prop where
  support : unionFine S ⊆ g.states
  kept : ∀ a,∀ s ∈ (S a).retained,(S a).fineWeight s ≤ g.kept a s
  wild : ∀ a,∀ l ≤ q,(S a).fallbackWeight l ≤ g.wild a l

def Supply.amount (g : Supply) (i : Fin 28) (scale : ℕ) :=
  (∑ s ∈ g.states, (∑ a,weight i a * (g.kept a s:ℚ)/scale) * max 0 (g.fees (.inl s))) +
   ∑ l ∈ range (i.val+2), (∑ a,weight i a * (g.wild a l:ℚ)/scale) * max 0 (g.fees (.inr l))

theorem extent (i : Fin 28) (S : Trio) (g : Supply) (h : Covers S (i.val+1) g)
    (T : Forward.Row → ℚ) (hf : ∀ s ∈ g.states,T (.inl s) ≤ g.fees (.inl s))
    (hw : ∀ l ≤ i.val+1,T (.inr l) ≤ g.fees (.inr l)) (scale : ℕ) :
    account S i scale T ≤ g.amount i scale := by
  apply add_le_add
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h.support ?_)
    · apply sum_le_sum
      intro s hs
      have nn : 0 ≤ massFine S i scale s := by
        apply sum_nonneg
        intro a _
        have := weightNN i a
        split <;> positivity
      refine (mul_le_mul_of_nonneg_left ((hf s (h.support hs)).trans (le_max_right 0 _)) nn).trans ?_
      apply mul_le_mul_of_nonneg_right _ (le_max_left ..)
      apply sum_le_sum
      intro a _
      have h0 := weightNN i a
      split
      next e =>
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.kept a s e)) h0) (by positivity)
      positivity
    intro s hs _
    apply mul_nonneg _ (le_max_left ..)
    apply sum_nonneg
    intro a _
    have := weightNN i a
    positivity
  apply sum_le_sum
  intro l hl
  have fit := Nat.le_of_lt_succ (mem_range.mp hl)
  have nn : 0 ≤ massWild S i scale l := by
    apply sum_nonneg
    intro a _
    have := weightNN i a
    positivity
  refine (mul_le_mul_of_nonneg_left ((hw l fit).trans (le_max_right 0 _)) nn).trans ?_
  apply mul_le_mul_of_nonneg_right _ (le_max_left ..)
  apply sum_le_sum
  intro a _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.wild a l fit)) (weightNN i a)) (by positivity)

#print axioms extent

/-- Certify one charge against the actual seven-step chain. The table may include
    additional states, which lets us construct it without computing the exact support. -/
theorem certify {D : Books} (ok : Correct D) (K : WidthPolicy) (Y : Values) (hy : Accepted D K Y)
    (i : Fin 28) (hi : 4 < i.val+1) (g : Supply)
    (carry : Covers (finalState D K i) (i.val+1) g)
    (hf : ∀ s ∈ g.states,Y i (.inl s) ≤ g.fees (.inl s))
    (hw : ∀ l ≤ i.val+1,Y i (.inr l) ≤ g.fees (.inr l))
    (x : ℚ) (bounded : g.amount i (2^192) ≤ x) : Tight.Witness (2^500) i x := by
  obtain ⟨J,h⟩ := witness ok hy i hi
  rw [line,if_neg (by omega)] at h
  exact ⟨J,h.trans ((extent i (finalState D K i) g carry (Y i) hf hw (2^192)).trans bounded)⟩
end Bulk.Capped
end

namespace Bulk.Capped
open Forward.RoundedRates

def grid : Books :=
  ⟨WarmCore.Cube16B1.data,WarmCore.Cube32B1.data,WarmCore.Cube64B1.data,WarmCore.Cube16B7.data⟩

theorem validated : Correct grid :=
  ⟨WarmCore.Cube16B1.valid,WarmCore.Cube32B1.valid,WarmCore.Cube64B1.valid,WarmCore.Cube16B7.valid⟩

def delivered (i : Fin 28) (K : Fin 3 → Forward.PolicyRow) :=
  Forward.Fast.trio (quoteTable grid) i (2^192) K

def endpointCost (i : Fin 28) (r : Forward.Row) :=
  ∑ d,Forward.RoundedRates.terminal (i.val+1) d r

theorem fastWitness (i : Fin 28) (h : 3 ≤ i.val+1) (K : Fin 3 → Forward.PolicyRow)
    (g : Supply) (carry : Covers (delivered i K) (i.val+1) g)
    (hf : ∀ s ∈ g.states, endpointCost i (.inl s) ≤ g.fees (.inl s))
    (hw : ∀ l ≤ i.val+1, endpointCost i (.inr l) ≤ g.fees (.inr l))
    (x : ℚ) (bounded : g.amount i (2^192) ≤ x) : Tight.Witness (2^500) i x := by
  have hi : 0 < (2^192:ℕ) := by positivity
  have le := Forward.Fast.joined (usable grid validated) i K hi h
  rw [viaEq] at le
  exact ⟨_,le.trans ((extent i (delivered i K) g carry (endpointCost i) hf hw (2^192)).trans bounded)⟩
end Bulk.Capped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
