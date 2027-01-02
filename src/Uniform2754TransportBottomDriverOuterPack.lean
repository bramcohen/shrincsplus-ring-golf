import Uniform2754TransportBottomDriverOuterLaw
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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

structure Supply where
  salt : ProbComp Salt
  answer : ProbComp (Option _root_.Alias29.Digest.Answer)
def Supply.draw (a : Supply) : ProbComp (Starts × DigTab) := do
  let r ← tab (fun (_ : Message) => a.salt)
  let H ← tab (fun (_ : Salt × Message) => a.answer)
  return (r,H)
variable (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
def inputs : Law I :=
  let p := fun e => (u e).draw
  let s := fun e => Mixed.fixedSample (p e)
  project (Mixed.law ξ p s) fun z => emit z.1 ((s z.1).out z.2).1 ((s z.1).out z.2).2
theorem inputs_avg (f : I → ℝ≥0∞) :
    avg (inputs ξ u emit) f = avg ξ fun e =>
      expectedValue (tab (fun (_ : Message) => (u e).salt)) fun r =>
        expectedValue (tab (fun (_ : Salt × Message) => (u e).answer)) fun H => f (emit e r H) := by
  let p := fun e => (u e).draw
  let s := fun e => Mixed.fixedSample (p e)
  unfold inputs
  rw [project_avg]
  have eq := Mixed.exact_law ξ p s (fun z => f (emit z.1 z.2.1 z.2.2))
  refine eq.symm.trans ?_
  apply congrArg (avg ξ)
  funext e
  simp only [p,Supply.draw,expectedValue_bind,expectedValue_pure]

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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

variable {Q : ℕ} (μ : Law I) (b : I → Model Q)
def select (i : I) (T : Table) : Option (I × Table) :=
  if T ∈ (b i).cfg.good then some (i,T) else none
def tested (f : Test I Q) (i : I) (T : Table) (d : Tape (Q-2)) : ℚ :=
  if T ∈ (b i).cfg.good then f i T d else 0
theorem mean_uniform (mass : ∀ i, (b i).mass = Fintype.card Table) (f : Test I Q) :
    meanOf μ b f = μ.ev fun i => (counting Table).ev fun T => (fair (Q-2)).ev (tested b f i T) := by
  unfold meanOf
  apply congrArg μ.ev
  funext i
  rw [counting_ev,mass]
  apply congrArg (fun x : ℚ => x / (Fintype.card Table:ℚ))
  have note (S : Finset Table) (F : Table → Tape (Q-2) → ℚ) :
      (∑ T ∈ S, (fair (Q-2)).ev (F T)) =
      ∑ T : Table, (fair (Q-2)).ev (fun t => if T ∈ S then F T t else 0) := by
    rw [←show univ.filter (fun T => T ∈ S) = S by ext T; simp]
    simp only [mem_filter,mem_univ,true_and,sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases h : T ∈ S <;> simp [h,RootGame.const]
  exact note (b i).cfg.good (f i)
theorem mean_avg (mass : ∀ i, (b i).mass = Fintype.card Table)
    (f : Test I Q) (nn : ∀ i T t, 0 ≤ f i T t) :
    ENNReal.ofReal (meanOf μ b f:ℝ) =
      avg μ fun i => avg (counting Table) fun T => avg (fair (Q-2)) fun t =>
        weighted f (select b i T) t := by
  have h (i T t) : 0 ≤ tested b f i T t := by
    unfold tested
    split; exact nn _ _ _; exact le_rfl
  have h' (i T) : 0 ≤ (fair (Q-2)).ev (tested b f i T) :=
    sum_nonneg fun t _ => mul_nonneg ((fair _).pos _) (h _ _ _)
  have h'' (i) : 0 ≤ (counting Table).ev (fun T => (fair (Q-2)).ev (tested b f i T)) :=
    sum_nonneg fun T _ => mul_nonneg ((counting Table).pos _) (h' _ _)
  rw [mean_uniform μ b mass,←avg_nonneg _ _ h'']
  apply congrArg (avg μ)
  funext i
  rw [←avg_nonneg _ _ (h' i)]
  apply congrArg (avg (counting Table))
  funext T
  rw [←avg_nonneg _ _ (h i T)]
  apply congrArg (avg (fair (Q-2)))
  funext t
  unfold tested select
  split
  · rfl
  · exact (congrArg ENNReal.ofReal (Rat.cast_zero (α:=ℝ))).trans ENNReal.ofReal_zero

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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

theorem commute {A B : Type} (μ : Law I) (a : ProbComp A) (b : ProbComp B) (f : I → A → B → ℝ≥0∞) :
    (expectedValue a fun x => expectedValue b fun y => avg μ fun i => f i x y) =
      avg μ fun i => expectedValue a fun x => expectedValue b (f i x) := by
  rw [avg_ev μ a (fun i x => expectedValue b (f i x))]
  apply congrArg (expectedValue a)
  funext x
  exact (avg_ev μ b (fun i => f i x)).symm
variable {Q L : ℕ} {w : Row} (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
    (b : I → Model Q) (block : E × Table → MiddleBlock (Q-2) L w)
def pick (j : E × Table) (r : Starts) (H : DigTab) := select b (emit j.1 r H) j.2

theorem reindex (mass : ∀ i, (b i).mass = Fintype.card Table)
    (salt : ∀ j, (config (block j).game).r0Dist = (u j.1).salt)
    (answer : ∀ j, (block j).dist = (u j.1).answer)
    (f : Test I Q) (nn : ∀ i T t, 0 ≤ f i T t) :
    ENNReal.ofReal (meanOf (inputs ξ u emit) b f:ℝ) =
      avg (together ξ (counting Table)) (fun j => billMap (block j) (pick emit b j) f) := by
  rw [mean_avg _ _ mass f nn,inputs_avg,together_avg]
  apply congrArg (avg ξ)
  funext e
  rw [commute (counting Table) _ _ (fun T r H => avg (fair (Q-2)) fun t =>
    weighted f (select b (emit e r H) T) t)]
  apply congrArg (avg (counting Table))
  funext T
  rw [commute (fair (Q-2)) _ _ (fun t r H => weighted f (select b (emit e r H) T) t)]
  simp only [billMap,pick,salt,answer]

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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

open Strong2754.Split
abbrev Coin (E : Type) (Q : ℕ) := (E × Table) × Tape (Q-2)
def coins (ξ : Law E) (Q : ℕ) : Law (Coin E Q) := together (together ξ (counting Table)) (fair (Q-2))
variable {Q L : ℕ} {w : Row} (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
    (b : I → Model Q) (block : E × Table → MiddleBlock (Q-2) L w)
    (tag : I → Table → Tape (Q-2) → Prop)
theorem matched_pick (matchData : ∀ e r H T, T ∈ (b (emit e r H)).cfg.good →
    (b (emit e r H)).cfg.Represents T r H (block (e,T)) ∧
    ∀ t, tag (emit e r H) T t → signal (block (e,T)).game ((block (e,T)).terminal t r H))
    (j : E × Table) : Matched b tag (block j) (pick emit b j) := by
  rcases j with ⟨e,W⟩
  intro r H i T hp
  have factor {X : Type} (p : Prop) [Decidable p] (x y : X) (g : X → Prop)
      (ok : p → g x) (h : (if p then some x else none) = some y) : g y := by
    split at h
    · rename_i u; exact (Option.some.inj h) ▸ ok u
    cases h
  exact factor (W ∈ (b (emit e r H)).cfg.good) (emit e r H,W) (i,T)
    (fun z => (b z.1).cfg.Represents z.2 r H (block (e,W)) ∧
      ∀ t, tag z.1 z.2 t → signal (block (e,W)).game ((block (e,W)).terminal t r H))
    (matchData e r H W) hp

def groups (game : Coin E Q → Game _root_.Alias29.Digest.Answer)
    (A : Coin E Q → Adv Salt Message _root_.Alias29.Digest.Answer) (side : ℚ)
    (mass : ∀ i, (b i).mass = Fintype.card Table)
    (salt : ∀ j, (config (block j).game).r0Dist = (u j.1).salt)
    (answer : ∀ j, (block j).dist = (u j.1).answer)
    (same : ∀ j t, game (j,t) = (block j).game)
    (driver : ∀ j t, A (j,t) = (block j).player t)
    (matchData : ∀ e r H T, T ∈ (b (emit e r H)).cfg.good →
      (b (emit e r H)).cfg.Represents T r H (block (e,T)) ∧
      ∀ t, tag (emit e r H) T t → signal (block (e,T)).game ((block (e,T)).terminal t r H))
    (residual : meanOf (inputs ξ u emit) b (otherPart b tag) ≤ side) :
    IndexGroups (coins ξ Q) game A Q L w (inputs ξ u emit) b side where
  J := E × Table
  finite := inferInstance
  outer := together ξ (counting Table)
  block := block
  ix j t := (j,t)
  separate := together_ev _ _
  same := same
  driver := driver
  tag := tag
  pick := pick emit b
  matched := matched_pick emit b block tag matchData
  reindex f nn := (reindex ξ u emit b block mass salt answer f nn).le
  residual := residual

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
open Channel

structure Scene where
  z : Config
  source : Data → z.Outcome → (Owner z.m × Coord → Finset Label) → Channel z.sz (Owner z.m × Coord)
  game : Game _root_.Alias29.Digest.Answer
  dist : ProbComp (Option _root_.Alias29.Digest.Answer)
  law : 𝒮[accDist (config game)] = 𝒮[dist]
  quiet : game.oth = pure false
namespace Scene
variable (x : Scene) (q : ℕ) (r : Starts) (H : DigTab)
def supply : Supply := ⟨(config x.game).r0Dist,x.dist⟩
def capped : Config := { x.z with adv := underCap x.z.adv q }
def useAt : Config := { x.capped q with setup := fun a o l =>
  ((x.source a o l).responding frame H (opening (config x.game) r H),(x.z.setup a o l).2) }
variable (T : Table) (o : x.z.Outcome) (h : x.z.actual T x.z.fuel o)
def channelAt :=
  x.source (evidence x.z.policy T) o
    (x.z.layout.build (x.z.menus T o h) (x.z.study T o h)).excluded
variable (L : ℕ) (perm : permitted q L) (w : Row)
def here (perm : permitted q L) : MiddleBlock q L w :=
  (x.capped q).block T o h (x.channelAt T o h) x.game w L x.z.adv x.dist rfl perm x.law x.quiet
theorem represents (perm : permitted q L) :
    (x.useAt q r H).Represents T r H (x.here q T o h L w perm) := by
  exact ⟨o,h,x.channelAt T o h,x.z.adv,rfl,perm,rfl,rfl⟩
def idle : MiddleBlock q L w where
  sz := x.z.sz
  Index := Empty
  SetupType := Unit
  layout := ⟨Empty.elim,Empty.elim,fun i => Empty.elim i⟩
  menu := Empty.elim
  initial := ⟨fun _ _ _ _ => default,fun _ _ => default,fun _ => default,
    ⟨fun _ => none,fun _ _ _ _ => ()⟩,(),0,fun _ => False⟩
  extra := fun _ _ => (0,0,⟨0,by decide⟩)
  task := .done false
  channel := ⟨fun _ _ _ => false,fun _ _ _ _ => none,fun _ _ _ _ => 0,fun _ _ _ => 0⟩
  game := x.game
  dist := x.dist
  law := x.law
  safe := trivial
  quiet := x.quiet
end Scene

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
open Channel

namespace Scene
variable (x : Scene) (q : ℕ) (T : Table) (L : ℕ) (w : Row) (perm : permitted q L)
def pack (perm : permitted q L) : MiddleBlock q L w :=
  if h : ∃ o, x.z.actual T x.z.fuel o then x.here q T _ h.choose_spec L w perm
  else x.idle q L w
def driver (t : Tape q) := (x.pack q T (2^40) tightO (.inl rfl)).player t
theorem game_eq : (x.pack q T L w perm).game = x.game := by
  unfold pack
  split <;> rfl
theorem dist_eq : (x.pack q T L w perm).dist = x.dist := by
  unfold pack
  split <;> rfl
theorem driver_eq (t : Tape q) : x.driver q T t = (x.pack q T L w perm).player t := by
  unfold driver pack
  split <;> rfl
variable (r : Starts) (H : DigTab)
def hit (t : Tape q) :=
  signal x.game ((x.pack q T (2^40) tightO (.inl rfl)).terminal t r H)
theorem both (δ : Dig) (A : Adv Salt Message _root_.Alias29.Digest.Answer)
    (i j : ℕ) (c : Projection.View) (a : q ≤ i) (b : q ≤ j) :
    erun δ r H A q i c = erun δ r H A q j c := by
  induction q generalizing A i j c with
  | zero => cases A <;> rfl
  | succ q ih =>
    cases A with
    | done => rfl
    | hq => exact ih _ i j _ (by omega) (by omega)
    | other k =>
      rw [erun,erun,ih k i j c (by omega) (by omega)]
    | sign =>
      cases i with
      | zero => omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact ih _ i j _ (by omega) (by omega)
theorem hit_iff (t : Tape q) : x.hit q T r H t ↔
    signal (x.pack q T L w perm).game ((x.pack q T L w perm).terminal t r H) := by
  unfold hit MiddleBlock.terminal
  rw [game_eq,game_eq,←driver_eq,←driver_eq]
  rcases perm with e|⟨e,h⟩
  · subst L; rfl
  · subst L
    rw [both q r H _ _ (2^40) q _ h le_rfl]
theorem covered (h : T ∈ (x.useAt q r H).good) :
    (x.useAt q r H).Represents T r H (x.pack q T L w perm) := by
  simp only [Config.good,useAt,capped,successes,mem_filter,mem_univ,true_and] at h
  have k : ∃ o, x.z.actual T x.z.fuel o := h
  unfold pack
  rw [dif_pos k]
  exact x.represents q r H T _ k.choose_spec L w perm
end Scene

end Outer
end
end Uniform2754.Compiler.Tape
