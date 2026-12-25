import Uniform2752Rows
import Alias29ColumnKeyLaws
namespace Uniform2752.Reuse
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
set_option exponentiation.threshold 10000

variable {D : Finset Query} {A Key : Type} [Fintype A] {keys : ProbComp Key}
    {lower : Key → ProbComp (Seed D)}

/-- A row of the digest search with the bound `P` of its class, packed with its types. -/
structure PhysicalRow (bad : (D → Ans) → Finset A) (P : ℚ) (a : A) where
  J : Type
  Ω : Type
  ι : Type
  [jf : Fintype J]
  [jd : DecidableEq J]
  [ofin : Fintype Ω]
  [one : Nonempty Ω]
  [af : Fintype ι]
  [ad : DecidableEq ι]
  row : Uniform2752.Reuse.Row bad P a J Ω ι

def PhysicalRow.test {bad : (D → Ans) → Finset A} {P : ℚ} {a : A}
    (p : PhysicalRow bad P a) {K : ℕ} (hPK : P * (K : ℚ) ≤ 1) : Test bad K a := by
  letI := p.jf
  letI := p.jd
  letI := p.ofin
  letI := p.one
  letI := p.af
  letI := p.ad
  exact p.row.test hPK

/-- One row per failure class (leaf, branch, suffix, top) and per key; `P c` is the bound of class
`c`. The 2,753 version fixed `P` by `pL` at levels `0..3`; here it is a parameter. -/
structure SplitForest (g : Seed D → Failures) (P : Fin 4 → ℚ) where
  leaf : ∀ sk i, PhysicalRow (fun t => (g (sk,t)).leaf) (P 0) i
  branch : ∀ sk i, PhysicalRow (fun t => (g (sk,t)).branch) (P 1) i
  suffix : ∀ sk i, PhysicalRow (fun t => (g (sk,t)).suffix) (P 2) i
  top : ∀ sk i, PhysicalRow (fun t => (g (sk,t)).top) (P 3) i

variable {P : Fin 4 → ℚ} {g : Seed D → Failures} {f : Key → Failures}

theorem joint_leaf (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t) (w : SplitForest g P)
    {K : ℕ} (hK : 0 < K) (hPK : P 0 * (K : ℚ) ≤ 1) (k : ℕ) :
    Joint keys (fun x => (f x).leaf) K k :=
  projectJoint prior (fun x => (f x).leaf) (fun z => (g z).leaf)
    (fun x t h => congrArg Failures.leaf (eq x t h)) hK (fun sk i => (w.leaf sk i).test hPK) k

theorem joint_branch (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t) (w : SplitForest g P)
    {K : ℕ} (hK : 0 < K) (hPK : P 1 * (K : ℚ) ≤ 1) (k : ℕ) :
    Joint keys (fun x => (f x).branch) K k :=
  projectJoint prior (fun x => (f x).branch) (fun z => (g z).branch)
    (fun x t h => congrArg Failures.branch (eq x t h)) hK (fun sk i => (w.branch sk i).test hPK) k

theorem joint_suffix (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t) (w : SplitForest g P)
    {K : ℕ} (hK : 0 < K) (hPK : P 2 * (K : ℚ) ≤ 1) (k : ℕ) :
    Joint keys (fun x => (f x).suffix) K k :=
  projectJoint prior (fun x => (f x).suffix) (fun z => (g z).suffix)
    (fun x t h => congrArg Failures.suffix (eq x t h)) hK (fun sk i => (w.suffix sk i).test hPK) k

theorem joint_top (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (eq : ∀ k, ∀ t ∈ support (lower k), f k = g t) (w : SplitForest g P)
    {K : ℕ} (hK : 0 < K) (hPK : P 3 * (K : ℚ) ≤ 1) (k : ℕ) :
    Joint keys (fun x => (f x).top) K k :=
  projectJoint prior (fun x => (f x).top) (fun z => (g z).top)
    (fun x t h => congrArg Failures.top (eq x t h)) hK (fun sk i => (w.top sk i).test hPK) k

#print axioms Uniform2752.Reuse.PhysicalRow.test
#print axioms Uniform2752.Reuse.joint_leaf
#print axioms Uniform2752.Reuse.joint_branch
#print axioms Uniform2752.Reuse.joint_suffix
#print axioms Uniform2752.Reuse.joint_top
end
end Uniform2752.Reuse
