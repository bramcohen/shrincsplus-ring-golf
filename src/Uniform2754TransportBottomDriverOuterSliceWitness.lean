import Uniform2754TransportBottomDriverOuterSliceMass
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
variable {M I : Type} [Fintype M] [Fintype I] {Q : ℕ}
def charge (m : Table → M) (f : Table → ℚ) (k : M) :=
  (∑ t ∈ fiber m k, f t) / (fiber m k).card
theorem mass_le (m : Table → M) (f : Table → ℚ) (k : M)
    (μ : Law I) (b : I → Model Q)
    (same : ∀ i, (b i).cfg.good = fiber m k)
    (norm : ∀ i, (b i).mass = (b i).cfg.good.card)
    (cover : ∀ t ∈ fiber m k, f t ≤ μ.ev (fun i => (b i).reward t)) :
    charge m f k ≤ μ.ev (fun i => (b i).amount) := by
  unfold charge
  refine (div_le_div_of_nonneg_right (sum_le_sum cover) (Nat.cast_nonneg _)).trans_eq ?_
  simp only [Law.ev,Model.amount,norm,same]
  rw [sum_comm]
  simp only [sum_div,mul_div_assoc,mul_sum]
#print axioms mass_le
theorem filter_eq {m : Table → M} {k : M} {z : Config}
    (bit : ∀ T, m T = k ↔ ∃ out, z.actual T z.fuel out) : z.good = fiber m k := by
  ext T
  simp only [fiber,Config.good,successes,mem_filter,mem_univ,true_and]
  exact (bit T).symm

theorem table_mean (m : Table → M) (f : Table → ℚ) :
    (counting Table).ev f = (weight m).ev (charge m f) := mask_mean m f
#print axioms table_mean
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
