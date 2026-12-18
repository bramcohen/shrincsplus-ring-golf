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

structure Forest (g : Seed D → Failures) where
  leaf : ∀ sk i, Row (fun t => (g (sk,t)).leaf) 0 i
  branch : ∀ sk i, Row (fun t => (g (sk,t)).branch) 1 i
  suffix : ∀ sk i, Row (fun t => (g (sk,t)).suffix) 2 i
  top : ∀ sk i, Row (fun t => (g (sk,t)).top) 3 i

theorem laws (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (f : K → Failures) (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t)
    (w : Forest g) : Laws keys f where
  h0 := projectJoint prior (fun x => (f x).leaf) (fun z => (g z).leaf)
    (fun x t h => congrArg Failures.leaf (eq x t h)) (by decide) (fun sk i => (w.leaf sk i).test) 110
  h1 := projectJoint prior (fun x => (f x).branch) (fun z => (g z).branch)
    (fun x t h => congrArg Failures.branch (eq x t h)) (by decide) (fun sk i => (w.branch sk i).test) 58
  h2 := projectJoint prior (fun x => (f x).suffix) (fun z => (g z).suffix)
    (fun x t h => congrArg Failures.suffix (eq x t h)) (by decide) (fun sk i => (w.suffix sk i).test) 3
  h3 := projectJoint prior (fun x => (f x).top) (fun z => (g z).top)
    (fun x t h => congrArg Failures.top (eq x t h)) (by decide) (fun sk i => (w.top sk i).test) 1
  h4 := projectJoint prior (fun x => (f x).branch) (fun z => (g z).branch)
    (fun x t h => congrArg Failures.branch (eq x t h)) (by decide) (fun sk i => (w.branch sk i).test) 121
  h5 := projectJoint prior (fun x => (f x).suffix) (fun z => (g z).suffix)
    (fun x t h => congrArg Failures.suffix (eq x t h)) (by decide) (fun sk i => (w.suffix sk i).test) 13
  h6 := projectJoint prior (fun x => (f x).top) (fun z => (g z).top)
    (fun x t h => congrArg Failures.top (eq x t h)) (by decide) (fun sk i => (w.top sk i).test) 6
#print axioms laws
end
end Alias29.Shortage.Keys
