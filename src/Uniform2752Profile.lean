import Uniform2752Forest
namespace Uniform2752.Reuse
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.Match Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {D : Finset Query} {A : Type} [Fintype A]

/-- An installed search for one key and one class, with its bound `P`. The 2,753 version took its
`Search` from `Lists`/`Owner` through `toSearch` (ranked scan, `pL`); here the `Search P` is given. -/
structure Installed (bad : (D → Ans) → Finset A) (P : ℚ) (a : A) where
  J : Type
  Ω : Type
  ι : Type
  [jf : Fintype J]
  [jd : DecidableEq J]
  [ofin : Fintype Ω]
  [one : Nonempty Ω]
  [af : Fintype ι]
  [ad : DecidableEq ι]
  p : Placement D J
  parse : (J → Ans) ≃ Ω × (ι → Ans)
  data : (D → Ans) → Search P Ω ι
  keep : ∀ x v b, b ≠ a → b ∈ bad (p.install x v) → b ∈ bad x
  fail : ∀ x v, a ∈ bad (p.install x v) → (data x).failed (parse v)

def Installed.asRow {bad : (D → Ans) → Finset A} {P : ℚ} {a : A}
    (s : Installed bad P a) : PhysicalRow bad P a where
  J := s.J
  Ω := s.Ω
  ι := s.ι
  jf := s.jf
  jd := s.jd
  ofin := s.ofin
  one := s.one
  af := s.af
  ad := s.ad
  row := by
    letI := s.jf
    letI := s.jd
    letI := s.ofin
    letI := s.one
    letI := s.af
    letI := s.ad
    exact ⟨s.p,s.parse,fun x => s.data x,s.keep,s.fail⟩

structure Profile (g : Seed D → Failures) (P : Fin 4 → ℚ) where
  leaf : ∀ sk i, Installed (fun t => (g (sk,t)).leaf) (P 0) i
  branch : ∀ sk i, Installed (fun t => (g (sk,t)).branch) (P 1) i
  suffix : ∀ sk i, Installed (fun t => (g (sk,t)).suffix) (P 2) i
  top : ∀ sk i, Installed (fun t => (g (sk,t)).top) (P 3) i

def Profile.forest {g : Seed D → Failures} {P : Fin 4 → ℚ} (p : Profile g P) :
    SplitForest g P :=
  ⟨fun s a => (p.leaf s a).asRow,fun s a => (p.branch s a).asRow,
   fun s a => (p.suffix s a).asRow,fun s a => (p.top s a).asRow⟩

#print axioms Uniform2752.Reuse.Installed.asRow
#print axioms Uniform2752.Reuse.Profile.forest
end
end Uniform2752.Reuse
