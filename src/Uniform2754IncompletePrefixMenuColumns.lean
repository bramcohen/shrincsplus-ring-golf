import Uniform2754IncompletePrefixWorst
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

open OrbitLimits
namespace Stem.Layout

theorem menuColumns (hn : 0 < q) (early : j.val < 34) (s : Finset Spot)
    (b : Plan → ℚ)
    (cap : ∀ d : ↥(catalog j k L q), price (plan d) *
      ((physicalRows j k hn d.val.first).moment (plan d).pattern.degree *
        columns (flat d) s) ≤ b (plan d)) :
    grouped (fun d : ↥(catalog j k L q) => columns (flat d) s) ≤
      ∑ u ∈ menu j k L q, b u := by
  refine worst _ (fun d => flatColumnNN d s) (fun u => physicalRows j k hn u.first)
    price b priceNN (layoutCharge hn early) ?_
  intro d
  rw [mul_assoc,mul_comm (columns (flat d) s)]
  exact cap d

#print axioms menuColumns
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
