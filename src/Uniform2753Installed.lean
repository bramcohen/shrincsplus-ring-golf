import Uniform2753Compact
import Uniform2753TwoPass
import Uniform2753Bits
namespace Uniform2753.Bridge.Tree
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.Match Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def layout : Fin 3 → Shape := ![Levels.first.shape,Levels.middle.shape,Levels.last.shape]
def charges : Fin 3 → ℕ := ![255,247,255]
def groups : Fin 3 → ℕ := ![511,991,511]
theorem fixed (i : Fin 3) :
    Cert i (layout i) (offers (i.val+1)) (charges i) (groups i) := by
  fin_cases i
  · exact Levels.first.cert
  · exact Levels.middle.cert
  · exact Levels.last.cert

variable {Ω ι : Type} {i : Fin 3}

theorem Run.twoPass {a b l p A B} {L : Ω → List A} {R : Ω → List B}
    (j : Uniform2753.Bridge.Node Ω l p) (width : l = 119 ∨ l = 120)
    (w : Wiring j L R) (left : Run Ω a L) (right : Run Ω b R)
    (x y : Ω → List j.γ) (hx : ∀ o z, z ∈ x o → j.seenAt o z)
    (hy : ∀ o z, z ∈ y o → j.seenAt o z) :
    Run Ω (.join j.m j.n j.T a b) (fun o => j.twoPass o (x o) (y o)) :=
  Run.join j width w left right _ (fun o => j.twoPass_eq o _ _ (hx o) (hy o))

structure Physical (i : Fin 3) (Ω ι : Type) where
  A : Type
  xs : Ω → List A
  run : Run Ω (layout i) xs
  pack : A ↪ ι
  e : Uniform2753.Fold.Row.Ranking i.succ
  t : ℕ
  fits : t < newCT (i.val + 1)

def Physical.search [Fintype Ω] (s : Physical i Ω ι) : Search (i.val+1) Ω ι where
  r := Uniform2753.Fold.Row.makeRanks i.succ s.e s.t s.fits
  unavailable o := ¬valid (offers (i.val+1)) (s.xs o)
  list o := (s.xs o).map s.pack
  shortage := (fixed i).price (by fin_cases i <;> decide) (by fin_cases i <;> decide) s.run
  distinct _ h := (not_not.mp h).1.map s.pack.injective
  length _ h := by rw [List.length_map]; exact (not_not.mp h).2

variable {D : Finset Query} {A : Type} [Fintype A]
structure Site (bad : (D → Ans) → Finset A) (i : Fin 3) (a : A) where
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
  data : (D → Ans) → Physical i Ω ι
  keep : ∀ x v b, b ≠ a → b ∈ bad (p.install x v) → b ∈ bad x
  fail : ∀ x v, a ∈ bad (p.install x v) → (data x).search.failed (parse v)

def Site.row {bad : (D → Ans) → Finset A} {a : A} (s : Site bad i a) :
    PhysicalRow bad (i.val+1) a where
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
    exact ⟨s.p,s.parse,fun x => (s.data x).search,s.keep,s.fail⟩

structure Sites (g : Seed D → Failures) where
  leaf : ∀ sk i, Installed (fun t => (g (sk,t)).leaf) 0 i
  branch : ∀ sk i, Site (fun t => (g (sk,t)).branch) 0 i
  suffix : ∀ sk i, Site (fun t => (g (sk,t)).suffix) 1 i
  top : ∀ sk i, Site (fun t => (g (sk,t)).top) 2 i

def Sites.forest {g : Seed D → Failures} (s : Sites g) : SplitForest g :=
  ⟨fun sk a => (s.leaf sk a).asRow,fun sk a => (s.branch sk a).row,
    fun sk a => (s.suffix sk a).row,fun sk a => (s.top sk a).row⟩
#print axioms Sites.forest
end
end Uniform2753.Bridge.Tree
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
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)


open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Experiment
theorem trees2753 {D : Finset Query} {lower : K → ProbComp (Seed D)}
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (forest : Uniform2753.Bridge.Tree.Sites g)
    {lo hiBill : ℚ} (screened : ClosedHigh.Screened lo hiBill)
    (large : hiBill ≤ 273258277/10^5) (pool : lo+hiBill ≤ 62378397285/10^7)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact via2753 keys fail coin v adv n Q amount gap actual prior g eq forest.forest
    screened large pool low hi hn c loss top
#print axioms trees2753
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
