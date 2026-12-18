import Uniform2754TransportBottomDriverOuterComparison
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
def exchange (i : I) (x : (I → A) × A) := (Function.update x.1 i x.2,x.1 i)
theorem back (i : I) : Function.Involutive (exchange (A:=A) i) := by
  rintro ⟨a,b⟩
  simp [exchange]
theorem refresh (i : I) (f : (I → A) → ℚ) :
    umean (I → A) f = umean (I → A) fun g => umean A fun a => f (Function.update g i a) := by
  let e : Equiv.Perm ((I → A) × A) := ⟨exchange i,exchange i,back i,back i⟩
  rw [←umean_prod_fst (B:=A) f,←umean_equiv e (fun x => f x.1),umean_prod]
  rfl
theorem swap {I A : Type} [Fintype I] [Fintype A] (f : I → A → ℚ) :
    (umean I fun i => umean A (f i)) = umean A fun a => umean I (fun i => f i a) := by
  have h := umean_equiv (Equiv.prodComm I A) (fun z => f z.2 z.1)
  rw [umean_prod,umean_prod] at h
  exact h
theorem replace (i : I) (f : A → (I → A) → ℚ)
    (stable : ∀ a g x, f a (Function.update g i x) = f a g) :
    (umean (I → A) fun g => f (g i) g) = umean A fun a => umean (I → A) (f a) := by
  rw [refresh i,swap]
  apply umean_congr
  intro a
  apply umean_congr
  intro g
  rw [Function.update_self,stable]
#print axioms replace

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
