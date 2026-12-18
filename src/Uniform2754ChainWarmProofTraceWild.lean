import Uniform2754ChainWarmProofTrace
import Uniform2754ChainWarmProofRound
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

def wild (q scale : ℕ) (w : ℕ → ℕ) : SumAt Row := fun f =>
  ∑ l ∈ range (q+1),(w l:ℚ)/scale * f (.inr l)

def bandWeight (n h y : ℕ) :=
  (min n 2).choose h * 4^h * ((n-min n 2).choose y * 2^y)

def projected (q k : ℕ) (M : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  ∑ l ∈ range (q+1), ∑ h ∈ range (min (q-l) 2+1), ∑ y ∈ range ((q-l)-min (q-l) 2+1),
    if h+y < k ∧ j ≤ l+(h+y) then w l * bandWeight (q-l) h y * M l (h+y) j else 0

theorem wildStep {scale den : ℕ} (hd : 0 < den) (hs : 0 < scale)
    (u k q p : ℕ) (A : PairCharges) (K : PolicyRow)
    (M : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ)
    (hM : ∀ l ≤ q, ∀ n ≤ q-l, n < k → ∀ j ≤ l+n,
      majorant A p l n j ≤ (M l n j:ℚ)/den) :
    Below q (push u k q A K p (wild q scale w))
      (wild q scale (fun j => up (projected q k M w j) den 1)) := by
  intro f nn
  simp only [wild,push,rank,arrive,fallback,banded,lift,scan,Nat.zero_add]
  refine le_trans (b:=∑ j ∈ range (q+1),
    ((projected q k M w j:ℚ)/den)/scale * f (.inr j)) ?_ ?_
  · simp only [projected,Nat.cast_sum,sum_div,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro l hl
    rw [mem_range] at hl
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro h hh
    rw [mem_range] at hh
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro y hy
    rw [mem_range] at hy
    have fit : h+y ≤ q-l := by omega
    by_cases small : h+y < k
    · rw [if_pos small]
      simp only [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show l+(h+y)+1 ≤ q+1 by omega)) ?_)
      · apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        rw [if_pos ⟨small,by omega⟩]
        refine le_trans (b:=(w l:ℚ)/scale * (Cohorts.unit (min (q-l) 2) 4 h *
            (Cohorts.unit (q-l-min (q-l) 2) 2 y * ((M l (h+y) j:ℚ)/den * f (.inr j))))) ?_ ?_
        · unfold Cohorts.unit
          iterate 3 apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (hM l (by omega) _ fit small _ (by omega)) (nn (.inr j) trivial)
        unfold Cohorts.unit bandWeight
        push_cast
        exact le_of_eq (by ring)
      intro j hj out
      rw [mem_range] at out
      simp [show ¬ j ≤ l+(h+y) by omega]
    simp [small]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (nn (.inr j) trivial)
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_one,div_one] using (upTight (projected q k M w j) hd (show 0 < 1 by decide)).1

#print axioms wildStep

def both (P : Shelf) (den u p l n t j : ℕ) :=
  let x : Key := ⟨l,n,t,0,0,0,0⟩
  price P den u p x false j + price P den u p x true j

theorem majorBound (P : Shelf) (den u p l n j z : ℕ)
    (all : ∀ t ≤ n, both P den u p l n t j ≤ z) :
    majorant (lanes P den u) p l n j ≤ (z:ℚ)/den := by
  unfold majorant peak
  apply max_le (by positivity)
  apply Finset.sup'_le
  intro t ht
  have a := all t (Nat.lt_succ_iff.mp (mem_range.mp ht))
  let x : Key := ⟨l,n,t,0,0,0,0⟩
  change lanes P den u (index p) ∅ x.live x.arrivals x.late j false +
      lanes P den u (index p) ∅ x.live x.arrivals x.late j true ≤ _
  rw [←priceEq,←priceEq,←add_div]
  change price P den u p x false j + price P den u p x true j ≤ z at a
  exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)

#print axioms majorBound
