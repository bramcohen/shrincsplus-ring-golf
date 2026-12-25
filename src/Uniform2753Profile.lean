import Uniform2753ListBudget
import Uniform2753Connection
namespace Uniform2753.Bridge
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.Match Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

structure Owner (Ω ι : Type) [Fintype Ω] where
  width : ℕ
  supported : width = 16 ∨ width = 32 ∨ width = 64
  unavailable : Ω → Prop
  price : pr unavailable ≤ Uniform2754.Shortage.bill width + 1/2^80
  list : Ω → List ι
  full : ∀ o, ¬ unavailable o → (list o).Nodup ∧ (list o).length = offers 0

def Requirements (Ω ι : Type) [Fintype Ω] : Fin 4 → Type :=
  Fin.cases (Owner Ω ι) (fun j => Lists j Ω ι)

variable {Ω ι : Type} [Fintype Ω]
def toSearch : ∀ i : Fin 4, Requirements Ω ι i → Ranks i.val → Search i.val Ω ι := by
  refine Fin.cases ?_ ?_
  · intro s r
    change Owner Ω ι at s
    exact ⟨r,s.unavailable,s.list,s.price.trans (ownerBudget _ s.supported),
      fun o h => (s.full o h).1, fun o h => (s.full o h).2⟩
  · intro j s r
    change Lists j Ω ι at s
    exact s.toSearch r

structure Input (i : Fin 4) (Ω ι : Type) [Fintype Ω] where
  e : Uniform2753.Fold.Row.Ranking i
  t : ℕ
  ok : t < newCT i.val
  lists : Requirements Ω ι i

def Input.search {i : Fin 4} (s : Input i Ω ι) : Search i.val Ω ι :=
  toSearch i s.lists (Uniform2753.Fold.Row.makeRanks i s.e s.t s.ok)

variable {D : Finset Query} {A : Type} [Fintype A]
structure Installed (bad : (D → Ans) → Finset A) (i : Fin 4) (a : A) where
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
  data : (D → Ans) → Input i Ω ι
  keep : ∀ x v b, b ≠ a → b ∈ bad (p.install x v) → b ∈ bad x
  fail : ∀ x v, a ∈ bad (p.install x v) → (data x).search.failed (parse v)

def Installed.asRow {bad : (D → Ans) → Finset A} {i : Fin 4} {a : A}
    (s : Installed bad i a) : PhysicalRow bad i.val a where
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
    exact ⟨s.p,s.parse,fun x => (s.data x).search,s.keep,s.fail⟩

structure Profile (g : Seed D → Failures) where
  leaf : ∀ sk i, Installed (fun t => (g (sk,t)).leaf) 0 i
  branch : ∀ sk i, Installed (fun t => (g (sk,t)).branch) 1 i
  suffix : ∀ sk i, Installed (fun t => (g (sk,t)).suffix) 2 i
  top : ∀ sk i, Installed (fun t => (g (sk,t)).top) 3 i

def Profile.forest {g : Seed D → Failures} (p : Profile g) : SplitForest g :=
  ⟨fun s a => (p.leaf s a).asRow,fun s a => (p.branch s a).asRow,
   fun s a => (p.suffix s a).asRow,fun s a => (p.top s a).asRow⟩
end
end Uniform2753.Bridge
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
theorem profile2753 {D : Finset Query} {lower : K → ProbComp (Seed D)}
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (g : Seed D → Failures)
    (eq : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (forest : Uniform2753.Bridge.Profile g)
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
#print axioms profile2753
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
