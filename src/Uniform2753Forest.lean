import Uniform2753Rows
import Alias29ColumnKeyLaws
namespace Uniform2753.Bridge
open Alias29.Shortage Alias29.Shortage.Keys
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
structure PhysicalRow (bad : (D → Ans) → Finset A) (i : Nat) (a : A) where
  J : Type
  Ω : Type
  ι : Type
  [jf : Fintype J]
  [jd : DecidableEq J]
  [ofin : Fintype Ω]
  [one : Nonempty Ω]
  [af : Fintype ι]
  [ad : DecidableEq ι]
  row : Uniform2753.Bridge.Row bad i a J Ω ι

def PhysicalRow.test {bad : (D → Ans) → Finset A} {i : Nat} {a : A}
    (p : PhysicalRow bad i a) (hi : i < 4) : Test bad (2^Alt131.B i-1) a := by
  letI := p.jf
  letI := p.jd
  letI := p.ofin
  letI := p.one
  letI := p.af
  letI := p.ad
  exact p.row.test hi

structure SplitForest (g : Seed D → Failures) where
  leaf : ∀ sk i, PhysicalRow (fun t => (g (sk,t)).leaf) 0 i
  branch : ∀ sk i, PhysicalRow (fun t => (g (sk,t)).branch) 1 i
  suffix : ∀ sk i, PhysicalRow (fun t => (g (sk,t)).suffix) 2 i
  top : ∀ sk i, PhysicalRow (fun t => (g (sk,t)).top) 3 i

theorem mixedLaws (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (f : K → Failures) (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t)
    (w : SplitForest g) : Laws keys f where
  h0 := projectJoint prior (fun x => (f x).leaf) (fun z => (g z).leaf)
    (fun x t h => congrArg Failures.leaf (eq x t h)) (by decide) (fun sk i => (w.leaf sk i).test (by decide)) 110
  h1 := projectJoint prior (fun x => (f x).branch) (fun z => (g z).branch)
    (fun x t h => congrArg Failures.branch (eq x t h)) (by decide) (fun sk i => (w.branch sk i).test (by decide)) 58
  h2 := projectJoint prior (fun x => (f x).suffix) (fun z => (g z).suffix)
    (fun x t h => congrArg Failures.suffix (eq x t h)) (by decide) (fun sk i => (w.suffix sk i).test (by decide)) 3
  h3 := projectJoint prior (fun x => (f x).top) (fun z => (g z).top)
    (fun x t h => congrArg Failures.top (eq x t h)) (by decide) (fun sk i => (w.top sk i).test (by decide)) 1
  h4 := projectJoint prior (fun x => (f x).branch) (fun z => (g z).branch)
    (fun x t h => congrArg Failures.branch (eq x t h)) (by decide) (fun sk i => (w.branch sk i).test (by decide)) 121
  h5 := projectJoint prior (fun x => (f x).suffix) (fun z => (g z).suffix)
    (fun x t h => congrArg Failures.suffix (eq x t h)) (by decide) (fun sk i => (w.suffix sk i).test (by decide)) 13
  h6 := projectJoint prior (fun x => (f x).top) (fun z => (g z).top)
    (fun x t h => congrArg Failures.top (eq x t h)) (by decide) (fun sk i => (w.top sk i).test (by decide)) 6
#print axioms mixedLaws
end
end Uniform2753.Bridge
