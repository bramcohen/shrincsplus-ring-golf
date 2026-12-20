import Uniform2754IncompletePrefixCohort
import Uniform2754IncompletePrefixMoment
import Uniform2754IncompletePrefixGrouped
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
variable {S : Finset ↥(catalog j k L q)} {u : Plan}

def charge (D : Ledger q) (d : ↥(catalog j k L q)) :=
  ∑ x, D.mass x * ∏ i ∈ labels d, D.rate x i

theorem planBill (same : ∀ d ∈ S, plan d = u) (D : Ledger q)
    (cost : ↥(catalog j k L q) → ℚ) {b : ℚ} (nn : 0 ≤ b)
    (cap : ∀ d ∈ S, probability (population d) * cost d ≤ b * charge D d) :
    ∑ d ∈ S, probability (population d) * cost d ≤ b * D.moment u.pattern.degree := by
  have lim := mul_le_mul_of_nonneg_left (aggregate same D.rate D.rateNN D.mass D.nn) nn
  rw [mul_sum] at lim
  exact (sum_le_sum cap).trans lim

def menu (j : Fin 44) (k : Fin 3) (L q : ℕ) :=
  univ.image (fun d : ↥(catalog j k L q) => plan d)

theorem menuBill (cost : ↥(catalog j k L q) → ℚ) (D : Plan → Ledger q)
    (b : Plan → ℚ) (nn : ∀ u ∈ menu j k L q, 0 ≤ b u)
    (cap : ∀ d, probability (population d) * cost d ≤ b (plan d) * charge (D (plan d)) d) :
    grouped cost ≤ ∑ u ∈ menu j k L q, b u * (D u).moment u.pattern.degree := by
  have maps (d : ↥(catalog j k L q)) (m : d ∈ univ) : plan d ∈ menu j k L q :=
    mem_image_of_mem (fun d : ↥(catalog j k L q) => plan d) m
  rw [grouped,←sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun u hu => planBill (fun _ m => (mem_filter.mp m).2)
    (D u) cost (nn u hu) ?_
  intro d m
  rw [←(mem_filter.mp m).2]
  exact cap d

#print axioms menuBill
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
