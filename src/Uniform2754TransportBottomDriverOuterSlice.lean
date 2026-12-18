import Uniform2754TransportBottomDriverOuterApply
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
variable {E A : Type} [Fintype E] [Fintype A] [Nonempty A]
def slice (S : Finset A) : Law A :=
  if h : S.Nonempty then
    ⟨fun i => if i ∈ S then (S.card:ℚ)⁻¹ else 0,
      fun i => by split; exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl,
      by
        have hp : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr h)
        rw [←sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,
          sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']⟩
  else counting A
theorem slice_ev (S : Finset A) (f : A → ℚ) :
    (slice S).ev (fun i => if i ∈ S then f i else 0) = (∑ i ∈ S, f i) / S.card := by
  unfold slice
  split
  · simp only [Law.ev,ite_mul,mul_ite,zero_mul,mul_zero]
    simp only [←sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,
      show S.filter (fun i => i ∈ S) = S by ext; simp,div_eq_mul_inv,sum_mul,mul_comm]
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [RootGame.const]
def mix (μ : Law E) (ν : E → Law A) : Law (E × A) where
  wt z := μ.wt z.1 * (ν z.1).wt z.2
  pos z := mul_nonneg (μ.pos _) ((ν z.1).pos _)
  unit := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,Law.unit,mul_one]
omit [Nonempty A] in
theorem mix_avg (μ : Law E) (ν : E → Law A) (f : E × A → ℝ≥0∞) :
    avg (mix μ ν) f = avg μ fun i => avg (ν i) fun j => f (i,j) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [mix,avg,sum_mul,Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (μ.pos _))]
  simp only [mul_comm,mul_left_comm]
#print axioms slice_ev
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
