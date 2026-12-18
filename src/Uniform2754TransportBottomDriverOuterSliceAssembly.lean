import Uniform2754TransportBottomDriverOuterSliceIntegrate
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
variable {K M : Type} [Fintype K] [Fintype M]
theorem disintegrate (ξ : Law K) (m : K → Table → M) (f : K → Table → ℚ) :
    (together ξ (counting Table)).ev (fun z => f z.1 z.2) =
      (mix ξ (fun i => weight (m i))).ev (fun z => charge (m z.1) (f z.1) z.2) := by
  rw [together_ev]
  have h (g : K × M → ℚ) :
      (mix ξ (fun i => weight (m i))).ev g = ξ.ev (fun i => (weight (m i)).ev fun k => g (i,k)) := by
    rw [Law.ev,Fintype.sum_prod_type]
    simp only [mix,Law.ev,mul_sum,mul_assoc]
  rw [h]
  exact congrArg ξ.ev (funext fun i => table_mean (m i) (f i))
#print axioms disintegrate
variable {E : Type} [Fintype E] (μ : Law E) (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData x Q y)
def Covers (m : Table → M) (k : M) (f : Table → ℚ) : Prop :=
  (∀ T ∈ fiber m k, f T ≤ 0) ∨
  ((∀ e T, m T = k ↔ ∃ out, (x e).z.actual T (x e).z.fuel out) ∧
    ∀ T ∈ fiber m k, f T ≤ (draws μ x).ev (fun i => (a i).reward T))

theorem keepSet (y : InputAt E) : (tablesOf x Q a y).cfg.good = (x y.1).z.good := by
  rfl
theorem priced (m : Table → M) (k : M) (f : Table → ℚ)
    (ok : Covers μ x Q a m k f) :
    ENNReal.ofReal (charge m f k:ℝ) ≤
    ENNReal.ofReal (((draws μ x).ev fun i => (tablesOf x Q a i).amount):ℝ) := by
  rcases ok with idle | ⟨flag,covered⟩
  · have h : charge m f k ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sum_nonpos idle) (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_of_nonpos (Rat.cast_nonpos.mpr h)]
    exact bot_le
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  refine mass_le m f k (draws μ x) (tablesOf x Q a) ?_ ?_ covered
  · intro y
    exact (keepSet x Q a y).trans (filter_eq (z:=(x y.1).z) (flag y.1))
  · intro y
    simp only [tablesOf]
#print axioms priced
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
