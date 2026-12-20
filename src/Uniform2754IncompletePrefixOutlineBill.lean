import Uniform2754IncompletePrefixOutline
import Uniform2754IncompletePrefixFrameMoment
import Uniform2754IncompletePrefixLayoutCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
local instance : DecidableEq Plan := Classical.decEq _
variable {S : Finset ↥(catalog j k L q)} {o : Outline}

theorem outlineBill (hn : 0 < q) (early : j.val < 34)
    (same : ∀ d ∈ S, outline (plan d) = o)
    (cost : ↥(catalog j k L q) → ℚ) {b : ℚ} (nn : 0 ≤ b)
    (cap : ∀ d ∈ S, cost d ≤ b) :
    ∑ d ∈ S, probability (population d) * cost d ≤
      (2 * (1/2:ℚ)^o.pattern.bits * b) * (allRows j k hn).moment o.pattern.degree := by
  have eq (u) (hu : u ∈ S.image plan) : outline u = o := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
    exact same d hd
  have pos : 0 ≤ 2 * (1/2:ℚ)^o.pattern.bits * b := by positivity
  have lim := mul_le_mul_of_nonneg_left
    (frameMoment j k hn o.pattern.degree (uniqueFrame eq)) pos
  have maps (d) (hd : d ∈ S) : plan d ∈ S.image plan := mem_image_of_mem _ hd
  rw [←sum_fiberwise_of_maps_to maps]
  rw [mul_sum] at lim
  refine le_trans (sum_le_sum fun u hu => ?_) lim
  have pat : u.pattern = o.pattern := congrArg Outline.pattern (eq u hu)
  rw [←pat]
  have hu' : 0 ≤ price u * b := mul_nonneg (priceNN u) nn
  refine planBill (u := u) (fun _ h => (mem_filter.mp h).2)
    (physicalRows j k hn u.first) cost hu' ?_
  intro d hd
  have e := layoutCharge hn early d
  change probability (population d) ≤ price (plan d) *
    charge (physicalRows j k hn (plan d).first) d at e
  rw [(mem_filter.mp hd).2] at e
  exact (mul_le_mul_of_nonneg_left (cap d (mem_filter.mp hd).1) (probNN _)).trans
    ((mul_le_mul_of_nonneg_right e nn).trans (le_of_eq (mul_right_comm ..)))

#print axioms outlineBill
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
