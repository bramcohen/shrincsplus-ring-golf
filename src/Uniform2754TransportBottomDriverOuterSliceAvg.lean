import Uniform2754TransportBottomDriverOuterSlice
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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

variable {Q : ℕ} (μ : Law I) (b : I → Model Q)
theorem mean_uniform (mass : ∀ i, (b i).mass = (b i).cfg.good.card) (f : Test I Q) :
    meanOf μ b f = μ.ev fun i => (slice (b i).cfg.good).ev fun T => (fair (Q-2)).ev (tested b f i T) := by
  unfold meanOf
  apply congrArg μ.ev
  funext i
  have note {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq A] (S : Finset A) (d : Law B) (F : A → B → ℚ) :
      (∑ t ∈ S, d.ev (F t)) / S.card = (slice S).ev (fun t => d.ev (fun u => if t ∈ S then F t u else 0)) := by
    rw [←slice_ev S (fun t => d.ev (F t))]
    apply congrArg (slice S).ev
    funext t
    by_cases h : t ∈ S <;> simp [h,RootGame.const]
  rw [mass i]
  exact note (b i).cfg.good (fair (Q-2)) (f i)
theorem mean_avg (mass : ∀ i, (b i).mass = (b i).cfg.good.card)
    (f : Test I Q) (nn : ∀ i T t, 0 ≤ f i T t) :
    ENNReal.ofReal (meanOf μ b f:ℝ) =
      avg μ fun i => avg (slice (b i).cfg.good) fun T => avg (fair (Q-2)) fun t =>
        weighted f (select b i T) t := by
  have h (i T t) : 0 ≤ tested b f i T t := by
    unfold tested
    split; exact nn _ _ _; exact le_rfl
  have h' (i T) : 0 ≤ (fair (Q-2)).ev (tested b f i T) :=
    sum_nonneg fun t _ => mul_nonneg ((fair _).pos _) (h _ _ _)
  have h'' (i) : 0 ≤ (slice (b i).cfg.good).ev (fun T => (fair (Q-2)).ev (tested b f i T)) :=
    sum_nonneg fun T _ => mul_nonneg ((slice (b i).cfg.good).pos _) (h' _ _)
  rw [mean_uniform μ b mass,←avg_nonneg _ _ h'']
  apply congrArg (avg μ)
  funext i
  rw [←avg_nonneg _ _ (h' i)]
  apply congrArg (avg (slice (b i).cfg.good))
  funext T
  rw [←avg_nonneg _ _ (h i T)]
  apply congrArg (avg (fair (Q-2)))
  funext t
  unfold tested select
  split
  · rfl
  · exact (congrArg ENNReal.ofReal (Rat.cast_zero (α:=ℝ))).trans ENNReal.ofReal_zero
#print axioms mean_avg


end Joint
end Outer
end
end Uniform2754.Compiler.Tape
