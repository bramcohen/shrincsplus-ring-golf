import Alias29ColumnTreeKeys
namespace Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
set_option exponentiation.threshold 10000
variable {D : Finset Query} {A K : Type} [Fintype A] {keys : ProbComp K}
 {lower : K → ProbComp (Seed D)} {d : Nat}
theorem projectJoint (prior : 𝒮[keys >>= lower] = 𝒮[original D])
  (f : K → Finset A) (g : Seed D → Finset A)
  (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t)
  (hd : 0 < d) (tests : ∀ sk i, Test (fun t => g (sk,t)) d i) (k : Nat) :
  Joint keys f d k := by
 intro s hs
 have e : Pr[fun z => s ⊆ g z | original D] = Pr[fun z => s ⊆ f z | keys] := by
  rw [probEvent_eq_ev_ind,probEvent_eq_ev_ind,←ev_congr_S prior,expectedValue_bind]
  apply congrArg (expectedValue keys)
  funext x
  calc
   _ = expectedValue (lower x) (fun _ => ind (s ⊆ f x)) := by
     apply le_antisymm <;> apply expectedValue_mono_of_support <;> intro y hy <;> rw [eq x y hy]
   _ = _ := ev_const _ _
 rw [← e]
 exact joint g hd tests k s hs
end
end Alias29.Shortage.Keys
