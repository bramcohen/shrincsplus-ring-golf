import Uniform2754ChainWarmProofBulkCell
import Uniform2754ChainWarmProofRows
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
namespace Bulk

abbrev D3 := finalLane HistU16B8N1.catalogue (2^500)
abbrev A3 (u : ℕ) := lanes shelf (2^500) u

def tail (c v f : ℕ) :=
  ∑ w : Mask, banded (3-c) (min (3-c) 2) fun n =>
    if 1 < c+n then 0 else ∑ j ∈ range (v+n+1),peak n (fun t => D3 w v n t j) *
      max 0 (bound c v n j f w.card)

theorem bandMono {n t : ℕ} (ht : t ≤ n) (F G : ℕ → ℚ)
    (h : ∀ i ≤ n,F i ≤ G i) : banded n t F ≤ banded n t G := by
  unfold banded lift scan
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  apply sum_le_sum
  intro b hb
  apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  apply h
  rw [mem_range] at ha hb
  omega

def MenuChecks : Prop :=
  (∀ d, ∀ m ∈ Bands.first d, Front d m) ∧ (∀ w,∀ i ≤ 1,Rear (lateClass w i) w)

theorem tailBound (ck : MenuChecks) {c v : ℕ} (hc : c ≤ 3) (hv : v ≤ c)
    (d : Fin 4) (m : Mask) (hm : m ∈ Bands.first d) :
    Tight.tailCost sharedRaw.expand 3 26 d D3 c v m ≤ tail c v m.card := by
  apply sum_le_sum
  intro w _
  apply bandMono (min_le_left ..)
  intro n hn
  have e (j) := roughBounded (j:=j) (show c+n ≤ 3 by omega) hv (ck.1 d m hm) (fun h => ck.2 w _ h)
  rw [if_pos (show n < 26 by omega)]
  split
  · rename_i t
    apply le_of_eq
    apply sum_eq_zero
    intro j _
    have z := e j
    rw [bound,if_pos t] at z
    rw [max_eq_left z,mul_zero]
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (e j)) (peakNN ..)

#print axioms tailBound
theorem testTail : tail 1 1 1 ≤ 1 := by decide +kernel
end Bulk
end

namespace Bulk
def panel : ℕ → ℕ → ℕ → ℚ
  | 0, 0, 1 => (30496287436836814812111494360777802140968363911798586102745936888427148049900775063513493 / 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976 : ℚ)
  | 1, 1, 1 => (25864993476192878980323124621296271064808744316980533055045654270546018165080664765038992637 / 1174271291386916613944740298394668513687841274454159935353645485766104512557304221731849499192384351515967488 : ℚ)
  | _, _, _ => 0
end Bulk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
