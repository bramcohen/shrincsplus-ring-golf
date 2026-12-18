import Uniform2754TransportBottomDriverOuterSlicePrice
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
variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A] [Nonempty A]
def exchangeRow (p : P) (z : (P → A) × A) : (P → A) × A :=
  (Function.update z.1 p z.2, z.1 p)
theorem twice (p : P) : Function.Involutive (exchangeRow (A:=A) p) := by
  rintro ⟨r,t⟩
  simp [exchangeRow]
def exchange (p : P) : ((P → A) × A) ≃ ((P → A) × A) :=
  ⟨exchangeRow p,exchangeRow p,twice p,twice p⟩
theorem refresh_row (p : P) (f : (P → A) → ℚ) :
    (counting (P → A)).ev f =
      (counting (P → A)).ev fun r => (counting A).ev fun t => f (Function.update r p t) := by
  let μ := together (counting (P → A)) (counting A)
  have law : μ = counting ((P → A) × A) := by
    unfold μ together counting
    congr 1
    funext z
    simp [Fintype.card_prod,mul_comm]
  have inv : μ.ev (fun z => f z.1) = μ.ev (fun z => f ((exchange p z).1)) := by
    rw [law,counting_ev,counting_ev]
    exact congrArg (fun v : ℚ => v / (Fintype.card ((P → A) × A):ℚ))
      (Equiv.sum_comp (exchange p) (fun z => f z.1)).symm
  unfold μ at inv
  rw [together_ev,together_ev] at inv
  simp only [RootGame.const] at inv
  exact inv
#print axioms refresh_row
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
