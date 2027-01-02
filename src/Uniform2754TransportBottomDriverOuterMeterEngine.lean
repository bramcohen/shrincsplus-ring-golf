import Uniform2754TransportBottomDriverOuterMeterPosted
namespace Uniform2754.Compiler.Tape
noncomputable section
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
open Channel
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

theorem off_target (q : Query) (ho : Outside (addr q)) : atQuery c ss U q = none := by
  unfold atQuery
  dsimp only
  split
  · unfold Layout.target
    split
    · rename_i h
      obtain ⟨o,b,v,r,eq,_⟩ := h
      exact (ho b v r eq).elim
    rfl
  rfl
def gauge (x : K × Coord → Label) : Meter.Gauge K :=
  ⟨x,atQuery c ss U,off_target c ss U⟩
def flatFee (s : Session sz) := if Outside (request s) then (0:ℚ) else Probe.ceiling
theorem flat_observe (s : Session sz) (r : K × Coord → Bool) :
    Meter.unitFee (observe (s,r)) = flatFee s := by
  rcases s with ⟨t,es⟩
  cases t with
  | done => exact (if_pos no_sign).symm
  | ask | sign => rfl
theorem mark_observe (x : K × Coord → Label) (s : Session sz) (r : K × Coord → Bool) (v : Menu.Answer) :
    Meter.mark (gauge c ss U x) v (observe (s,r)) ↔ nextLabel c ss U s = some (Menu.label v) := by
  rw [nextAt]
  rcases s with ⟨t,es⟩
  cases t <;> rfl
theorem probe_lives (p : Place) (i : Fin n) (a : ℕ) (h : Adaptive.probe d (row c ss U d p) U i a) :
    ¬ Outside (request (snapshot c ss U d i.val)) := by
  obtain ⟨y,g,live,_⟩ := h
  rw [←recreate c ss U d p y g i.val i.isLt.le]
  intro out
  unfold Action.live firstOperand RequestView.parse at live
  split at live
  · rename_i e
    obtain ⟨_,b,v,r,eq,_⟩ := e
    exact out b v r eq
  simp [Layout.classify] at live
theorem flat_bound (b : Table) (i : Fin n) :
    price c ss d b U i ≤ flatFee (snapshot c ss U d i.val) := by
  unfold price Adaptive.price flatFee
  split
  · rename_i e
    obtain ⟨p,_,a,h⟩ := e
    rw [freeze] at h
    exact le_of_eq (if_neg (probe_lives c ss U d p i a h)).symm
  split
  · exact le_rfl
  exact Action.middlePair.ni
end Services
end Joint
end Outer
end
noncomputable section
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
open Channel
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

structure Feed (sz : Sizes) where
  issue : History sz → Message → Option (Salt × _root_.Alias29.Digest.Answer) → Option (Signature sz)
  digest : History sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256
variable (f : Feed sz)
def channel : Channel sz (Empty × Coord) where
  grant _ _ _ := false
  payload es m _ := f.issue es m
  fiber es q _ := f.digest es q
  other es q _ := (response c ss U d).read es q
theorem immediate (es : History sz) (q : Query) (i : Fin n)
    (at_i : es.length = i.val) (e : Tape n) (same : d i = e i) :
    (response c ss U d).read es q = (response c ss U e).read es q := by
  have ok : es.length < n := at_i.trans_lt i.isLt
  have he : (⟨es.length,ok⟩ : Fin n) = i := Fin.ext at_i
  simp only [response,joined,panel,assemble,entry]
  split
  · simp only [sb,readout,portion,dif_pos ok,he,same]
  rfl
theorem in_time : Timed (fun t : Tape n => channel c ss U t f) 0 := by
  constructor
  intro i es at_i v w same
  exact ⟨rfl,rfl,rfl,funext fun q => funext fun _ => immediate c ss U v es q i (by simpa using at_i) w same⟩
def zeroLabel : Empty × Coord → Label := fun _ => (0,0)
end Services
end Joint
end Outer
end
noncomputable section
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
open Channel
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (f : Feed sz) (δ : Dig) (r : Starts) (H : DigTab) (z : Common sz) (tt : Place → Spec sz)
structure Routed : Prop where
  tree : c.tree = z.tree
  targets : atQuery c ss U = atQuery z tt U
  ordinary : ∀ es q, frame q = none → (response c ss U d).read es q = (response z tt U d).read es q
  framed : ∀ es q j, frame q = some j → f.digest es q (H j) = (response z tt U d).read es q
  issue : ∀ es m, f.issue es m (opening δ r H m) = (response z tt U d).sign es m
def service := (channel c ss U d f).responding frame H (opening δ r H)
def driven : Run := ⟨sz,Empty × Coord,service c ss U d f δ r H,c.tree,zeroLabel⟩
variable (route : Routed c ss U d f δ r H z tt)
include route in
theorem aligned_at (s : Session sz) (x : View (Empty × Coord)) (y : View Empty) :
    Run.compatible (service c ss U d f δ r H) (response z tt U d).plain s x y := by
  rcases s with ⟨pg,es⟩
  cases pg with
  | done => trivial
  | sign m _ => exact route.issue es m
  | ask q _ =>
    intro _
    simp only [service,responding,selected]
    cases e : frame q with
    | none => exact route.ordinary es q e
    | some j => exact route.framed es q j e
include route in
theorem runs (i : ℕ) :
    (driven c ss U d f δ r H).state i = snapshot z tt U d i := by
  induction i with
  | zero => exact congrArg (fun t : Raw sz Bool => (t,([] : History sz))) route.tree
  | succ i ih =>
    unfold snapshot at ih ⊢
    rw [Run.next,Run.next,ih]
    exact Run.next_eq _ _ _ _ _ (aligned_at c ss U d f δ r H z tt route _ _ _)
end Services
end Joint
end Outer
end
noncomputable section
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
open Channel
variable {sz : Sizes} {K : Type} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (f : Feed sz) (δ : Dig) (r : Starts) (H : DigTab) (z : Common sz) (tt : Place → Spec sz)
  (L : ℕ)
def endingAt := (channel c ss U d f).ending δ r H zeroLabel c.tree [] (fun _ => false) n L emptyCore
def evaluated (i : Fin n) :=
  Meter.revised (gauge c ss U zeroLabel) c.tree (channel c ss U d f) (endingAt c ss U d f δ r H L) n i
variable (route : Routed c ss U d f δ r H z tt) (safe : c.tree.Safe L)
include route safe
theorem eval_at (i : Fin n) :
    ∃ rel, evaluated c ss U d f δ r H L i = observe (snapshot z tt U d i.val, rel) := by
  have h := (channel c ss U d f).states_from_terminal δ r H zeroLabel c.tree n L safe emptyCore
    (tinv_empty _ _ _)
  let p := (service c ss U d f δ r H).machine c.tree
  refine ⟨(p.run zeroLabel i.val).2,?_⟩
  rw [←runs c ss U d f δ r H z tt route]
  exact congrFun h i
theorem tick_pay (b : Table) (i : Fin n) :
    ENNReal.ofReal (price z tt d b U i : ℝ) ≤ Meter.fee (evaluated c ss U d f δ r H L i) := by
  obtain ⟨rel,e⟩ := eval_at c ss U d f δ r H z tt L route safe i
  rw [e,Meter.fee,flat_observe]
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (flat_bound z tt U d b i))
theorem tick_mark (i : Fin n) :
    Meter.mark (gauge c ss U zeroLabel) (d i) (evaluated c ss U d f δ r H L i) ↔ mark z tt U d i := by
  obtain ⟨rel,e⟩ := eval_at c ss U d f δ r H z tt L route safe i
  rw [e,mark_observe,mark,nextAt,nextAt,route.targets]
end Services
end Joint
end Outer
end
noncomputable section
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
open Channel
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (U : Table)
    (Q : ℕ) (d : Tape (Q-2)) (f : Feed sz) (g : Game _root_.Alias29.Digest.Answer)
    (r : Starts) (H : DigTab) (z : Common sz) (tt : Place → Spec sz) (L : ℕ)
def alarm := signal g (endingAt c ss U d f (config g) r H L)
theorem nonnegative (b : Table) (i : Fin (Q-2)) : 0 ≤ price z tt d b U i := by
  unfold price Adaptive.price
  split
  · exact Action.middlePair.ni
  exact le_rfl
theorem premium_nn (tag : Table → Tape (Q-2) → Prop) : 0 ≤ premium z tt Q U d tag := by
  unfold premium flag
  split <;> decide
theorem bill_nn (tag : Table → Tape (Q-2) → Prop) (b : Table) : 0 ≤ bill z tt Q U d tag b :=
  add_nonneg (sum_nonneg (fun i _ => nonnegative U Q d z tt b i)) (premium_nn U Q d z tt tag)
theorem to_reader (route : Routed c ss U d f (config g) r H z tt) (safe : c.tree.Safe L)
    (tag : Table → Tape (Q-2) → Prop) (b : Table)
    (fires : tag U d → alarm c ss U Q d f g r H L) :
    ENNReal.ofReal (bill z tt Q U d tag b : ℝ) ≤
      Stopped.Reader.readout g (Meter.reward (gauge c ss U zeroLabel) c.tree d (channel c ss U d f))
        (endingAt c ss U d f (config g) r H L) := by
  rw [bill, Rat.cast_add, ENNReal.ofReal_add
    (Rat.cast_nonneg.mpr (sum_nonneg (fun i _ => nonnegative U Q d z tt b i)))
    (Rat.cast_nonneg.mpr (premium_nn U Q d z tt tag)),add_comm]
  unfold Stopped.Reader.readout
  dsimp only
  apply add_le_add
  · unfold premium flag
    split
    · rename_i e
      simp only [Rat.cast_one,ENNReal.ofReal_one]
      split
      · exact le_rfl
      rename_i h
      exfalso
      apply h
      rcases e with sig|mark
      · exact Or.inl (fires sig)
      right
      by_contra none
      apply mark
      unfold alive
      rw [flag,if_pos]
      intro i _ hi
      exact none ⟨i,(tick_mark c ss U d f (config g) r H z tt L route safe i).mpr hi⟩
    simp
  rw [Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => Rat.cast_nonneg.mpr (nonnegative U Q d z tt b i))]
  exact sum_le_sum (fun i _ => tick_pay c ss U d f (config g) r H z tt L route safe b i)
end Services
end Joint
end Outer
end
noncomputable section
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
open Channel
abbrev DigGame := Game _root_.Alias29.Digest.Answer
structure Engine where
  sz : Sizes
  c : Common sz
  ss : Place → Spec sz
  f : Feed sz
namespace Engine
variable (a : Engine) (g : DigGame) (U : Table) (Q : ℕ) (t : Tape (Q-2))
    (L : ℕ) (r : Starts) (H : DigTab)
def meter := gauge a.c a.ss U zeroLabel
def channels := channel a.c a.ss U t a.f
def driver := Meter.player (a.meter U) a.c.tree (a.channels U Q) t
def reward := Meter.reward (a.meter U) a.c.tree t (a.channels U Q t)
def paid := Stopped.Reader.readout g (a.reward U Q t)
    (endingAt a.c a.ss U t a.f (config g) r H L)
def invoice (x : ℚ) :=
  ENNReal.ofReal (x:ℝ) ≤ avg (fair (Q-2)) (fun d => a.paid g U Q d L r H)
theorem billable (safe : a.c.tree.Safe L) (z : Common a.sz) (tt : Place → Spec a.sz)
    (tag : Table → Tape (Q-2) → Prop) (b : Table)
    (wired : ∀ d : Tape (Q-2), Routed a.c a.ss U d a.f (config g) r H z tt)
    (hit : ∀ d, tag U d → alarm a.c a.ss U Q d a.f g r H L) :
    a.invoice g U Q L r H ((fair (Q-2)).ev (fun t => bill z tt Q U t tag b)) := by
  unfold invoice
  rw [←avg_nonneg _ _ (fun t => bill_nn U Q t z tt tag b)]
  exact avg_mono _ (fun t => to_reader a.c a.ss U Q t a.f g r H z tt L (wired t) safe tag b (hit t))
theorem posted_total (safe : a.c.tree.Safe L) (quiet : g.oth = pure false)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (law : 𝒮[accDist (config g)] = 𝒮[dd])
    (w : Windows.Row) :
    avg (fair (Q-2)) (fun d => tables g dd (a.driver U Q d) (Q-2) L (a.reward U Q d)) ≤
      avg (fair (Q-2)) (Stopped.Reader.posted g (a.driver U Q) (Q-2) L w) :=
  Meter.posted_pay (a.meter U) a.c.tree g L (a.channels U Q) w safe quiet
    (in_time a.c a.ss U a.f) dd law
end Engine
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
