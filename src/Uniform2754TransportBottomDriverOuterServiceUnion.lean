import Uniform2754TransportBottomDriverOuterServiceSignal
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
namespace Services
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (S : Finset Table) (f : Table → ℚ) (fee : Table → Tape (Q-2) → ℚ)
    (tag : Table → Tape (Q-2) → Prop)
theorem pay_with (b R : Table) (k : Mask) (side : Table → Tape (Q-2) → ℚ)
    (h : ∀ T ∈ accepted R c ss k, ∀ t, ∀ W ∈ accepted R c ss k,
      Coupled c ss T t W →
      f W ≤ loss c ss t b T + premium c ss Q T t tag + side T t) :
    let A := accepted R c ss k
    (∑ T ∈ A, (f T - feeMean Q side T)) ≤
      ∑ T ∈ A, (fair (Q-2)).ev (fun t => bill c ss Q T t tag b) := by
  intro A
  have bound := averageCompare A (fun T => assignment c ss T (Q-2))
    (opened c ss R k (Q-2)) f
    (fun T t => loss c ss t b T + premium c ss Q T t tag + side T t)
    (fun T e t W g same copied => h T e t W g ⟨same,copied⟩)
  rw [sum_sub_distrib,sub_le_iff_le_add]
  simp only [RootGame.add,sum_add_distrib] at bound
  refine bound.trans (add_le_add ?_ le_rfl)
  unfold bill
  simp only [RootGame.add,sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [←commuteEv,←commuteEv]
  apply RootGame.mono
  intro t
  exact recover A (loss c ss t b) (fun T => ∑ i, price c ss t b T i) (charge R c ss t b k)
#print axioms pay_with
theorem all_paid (b R : Table) (k : Mask)
    (a : SignalEvents c ss Q sk oracle (accepted R c ss k) f fee tag) :
    let A := accepted R c ss k
    (∑ T ∈ A, (f T - feeMean Q fee T)) ≤ ∑ T ∈ A, (fair (Q-2)).ev (fun t => bill c ss Q T t tag b) := by
  refine pay_with c ss Q f tag b R k fee ?_
  intro T e t W g cp
  exact inclusive c ss Q sk oracle T t W (accepted R c ss k) f fee tag b a e g cp
#print axioms all_paid
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
