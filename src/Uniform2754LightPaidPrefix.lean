import Uniform2754LightTicketProjection
import Uniform2754LightThreeTickets

/-! UNTESTED. No comparison of prices is needed on zero-count
prefixes, including those whose occupancy labels are legal. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
def MarkedDomain (q : ℕ) (w : Window) : Prop :=
  domain q w ∧ w.tx < 2 ∧ w.ty < 2 ∧ w.tz < 2

theorem prefix_le_on_paid (q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (fee cache : Window → ℕ)
    (ok : ∀ w, MarkedDomain q w → ordinary w + wild w.k ≠ 0 → fee w ≤ cache w) :
    prefixAmount q ordinary wild fee ≤ prefixAmount q ordinary wild cache := by
  unfold prefixAmount
  rw [← sum_allMarked_amountAt, ← sum_allMarked_amountAt]
  refine sum_le_sum fun s hs => ?_
  let w := Paired.Duty.start s
  let n := ordinary w + wild w.k
  change (if n == 0 then 0 else n * fee w) ≤ (if n == 0 then 0 else n * cache w)
  split
  · exact le_rfl
  · rename_i nz
    apply Nat.mul_le_mul_left
    apply ok w
    · obtain ⟨hv, a, b, c, hx, hy, hz⟩ :=
        (mem_image_start q _).mp (mem_image_of_mem Paired.Duty.start hs)
      unfold w
      exact ⟨⟨hv, by omega, by omega, by omega, hx, hy, hz⟩,
        Nat.lt_succ_of_le a, Nat.lt_succ_of_le b, Nat.lt_succ_of_le c⟩
    · exact fun z => nz (beq_iff_eq.mpr z)

#print axioms prefix_le_on_paid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
