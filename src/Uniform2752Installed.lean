import Uniform2752Compact
import Uniform2752TwoPass
import Uniform2752Bits
import Uniform2752Profile
set_option autoImplicit false

/-! UNTESTED port of `Uniform2753Installed`.  2,753 pins: `layout = ![first,middle,last]`, charges `![255,247,255]`, groups
`![511,991,511]`, `fixed` (Cert of the three pinned plans), `Physical.search` (built a `Search (i+1)` from `Fold.Row.Ranking` /
`makeRanks` / `newCT`) and the four `Sites` rows with levels 0,0,1,2.
Here: the layout is any `Compact` (`Uniform2752Compact`); `Physical` carries the bound `P` of its class and the proof that the
unavailability event of the run has probability <= P (`bound`; from `Cert.bound` plus the product marginal -- NOT proved here,
it is a field), and `Physical.search` is the `Search P` of `Uniform2752Rows`; `Site`/`Sites` mirror `Uniform2752.Reuse.Installed`/`Profile`
but with the `Physical` data.  `Run.twoPass` is verbatim (no numerals besides the limb widths 119/120 of `Run.join`). -/
namespace Uniform2752.Reuse.Tree
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.Match Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {Ω ι : Type}

theorem Run.twoPass {a b l p A B} {L : Ω → List A} {R : Ω → List B}
    (j : Uniform2752.Reuse.Node Ω l p) (width : l = 119 ∨ l = 120)
    (w : Wiring j L R) (left : Run Ω a L) (right : Run Ω b R)
    (x y : Ω → List j.γ) (hx : ∀ o z, z ∈ x o → j.seenAt o z)
    (hy : ∀ o z, z ∈ y o → j.seenAt o z) :
    Run Ω (.join j.m j.n j.T a b) (fun o => j.twoPass o (x o) (y o)) :=
  Run.join j width w left right _ (fun o => j.twoPass_eq o _ _ (hx o) (hy o))

/-- A run of the shape `a` whose output list is packed into the search alphabet `ι`; `n` is the required list length
(2,753: `offers (i+1)`), `P` the search bound of the class. -/
structure Physical [Fintype Ω] (P : ℚ) (a : Shape) (n : ℕ) (Ω ι : Type) where
  A : Type
  xs : Ω → List A
  run : Run Ω a xs
  pack : A ↪ ι
  bound : pr (fun p : Ω × (ι → Ans) => ¬valid n (xs p.1)) ≤ (P : ℝ)

def Physical.search [Fintype Ω] {P : ℚ} {a : Shape} {n : ℕ} (s : Physical P a n Ω ι) :
    Search P Ω ι where
  failed p := ¬valid n (s.xs p.1)
  bound := s.bound

variable {D : Finset Query} {A : Type} [Fintype A]
structure Site (bad : (D → Ans) → Finset A) (P : ℚ) (a : Shape) (n : ℕ) (x : A) where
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
  data : (D → Ans) → Physical P a n Ω ι
  keep : ∀ y v b, b ≠ x → b ∈ bad (p.install y v) → b ∈ bad y
  fail : ∀ y v, x ∈ bad (p.install y v) → (data y).search.failed (parse v)

def Site.row {bad : (D → Ans) → Finset A} {P : ℚ} {a : Shape} {n : ℕ} {x : A}
    (s : Site bad P a n x) : Uniform2752.Reuse.PhysicalRow bad P x where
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
    letI := s.ofin
    exact ⟨s.p,s.parse,fun y => (s.data y).search,s.keep,s.fail⟩

/-- Rows of the three tree classes (2,753: shapes `layout i`, lengths `offers (i+1)`); the leaf class is an
`Uniform2752.Reuse.Installed` row. -/
structure Sites (g : Seed D → Failures) (P : Fin 4 → ℚ) (a : Fin 3 → Shape) (n : Fin 3 → ℕ) where
  leaf : ∀ sk i, Uniform2752.Reuse.Installed (fun t => (g (sk,t)).leaf) (P 0) i
  branch : ∀ sk i, Site (fun t => (g (sk,t)).branch) (P 1) (a 0) (n 0) i
  suffix : ∀ sk i, Site (fun t => (g (sk,t)).suffix) (P 2) (a 1) (n 1) i
  top : ∀ sk i, Site (fun t => (g (sk,t)).top) (P 3) (a 2) (n 2) i

def Sites.forest {g : Seed D → Failures} {P : Fin 4 → ℚ} {a : Fin 3 → Shape} {n : Fin 3 → ℕ}
    (s : Sites g P a n) : Uniform2752.Reuse.SplitForest g P :=
  ⟨fun sk x => (s.leaf sk x).asRow,fun sk x => (s.branch sk x).row,
    fun sk x => (s.suffix sk x).row,fun sk x => (s.top sk x).row⟩
#print axioms Uniform2752.Reuse.Tree.Sites.forest
end
end Uniform2752.Reuse.Tree
