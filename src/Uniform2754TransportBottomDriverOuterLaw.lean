import Uniform2754TransportBottomDriverMiddleIndex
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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

def together (μ : Law I) (ν : Law J) : Law (I × J) where
  wt z := μ.wt z.1 * ν.wt z.2
  pos _ := mul_nonneg (μ.pos _) (ν.pos _)
  unit := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,ν.unit,mul_one,μ.unit]
theorem together_ev (μ : Law I) (ν : Law J) (f : I × J → ℚ) :
    (together μ ν).ev f = μ.ev fun i => ν.ev fun j => f (i,j) := by
  rw [Law.ev,Fintype.sum_prod_type]
  simp only [together,Law.ev,mul_sum,mul_assoc]
theorem together_avg (μ : Law I) (ν : Law J) (f : I × J → ℝ≥0∞) :
    avg (together μ ν) f = avg μ fun i => avg ν fun j => f (i,j) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [together,avg,sum_mul,Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (μ.pos _))]
  simp only [mul_comm,mul_left_comm]
local instance eqDec (X : Type) : DecidableEq X := Classical.typeDecidableEq X
def project (μ : Law I) (p : I → J) : Law J where
  wt j := ∑ i, if p i = j then μ.wt i else 0
  pos _ := sum_nonneg fun i _ => by split; exact μ.pos i; exact le_rfl
  unit := by
    rw [sum_comm]
    simp [μ.unit]
theorem project_avg (μ : Law I) (p : I → J) (f : J → ℝ≥0∞) :
    avg (project μ p) f = avg μ fun i => f (p i) := by
  have hn (i j) : (0:ℝ) ≤ ((if p i = j then μ.wt i else 0 : ℚ):ℝ) := by
    apply Rat.cast_nonneg.mpr
    split
    · exact μ.pos i
    exact le_rfl
  simp only [avg,project,Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i _),mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (p i)]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  · simp
def counting (I : Type) [Fintype I] [Nonempty I] : Law I :=
  ⟨fun _ => (Fintype.card I : ℚ)⁻¹,fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),by
    have hp : (0:ℚ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']⟩
theorem counting_ev [Nonempty I] (f : I → ℚ) :
    (counting I).ev f = (∑ i, f i) / Fintype.card I := by
  simp only [Law.ev,counting,div_eq_mul_inv,mul_comm,←sum_mul]
#print axioms project_avg
#print axioms together_avg

end Outer
end
end Uniform2754.Compiler.Tape
