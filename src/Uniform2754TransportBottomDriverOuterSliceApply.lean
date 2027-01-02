import Uniform2754TransportBottomDriverOuterApply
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
variable {E A : Type} [Fintype E] [Fintype A] [Nonempty A]
def slice (S : Finset A) : Law A :=
  if h : S.Nonempty then
    ⟨fun i => if i ∈ S then (S.card:ℚ)⁻¹ else 0,
      fun i => by split; exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl,
      by
        have hp : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr h)
        rw [←sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,
          sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']⟩
  else counting A
theorem slice_ev (S : Finset A) (f : A → ℚ) :
    (slice S).ev (fun i => if i ∈ S then f i else 0) = (∑ i ∈ S, f i) / S.card := by
  unfold slice
  split
  · simp only [Law.ev,ite_mul,mul_ite,zero_mul,mul_zero]
    simp only [←sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,
      show S.filter (fun i => i ∈ S) = S by ext; simp,div_eq_mul_inv,sum_mul,mul_comm]
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [RootGame.const]
def mix (μ : Law E) (ν : E → Law A) : Law (E × A) where
  wt z := μ.wt z.1 * (ν z.1).wt z.2
  pos z := mul_nonneg (μ.pos _) ((ν z.1).pos _)
  unit := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,Law.unit,mul_one]
omit [Nonempty A] in
theorem mix_avg (μ : Law E) (ν : E → Law A) (f : E × A → ℝ≥0∞) :
    avg (mix μ ν) f = avg μ fun i => avg (ν i) fun j => f (i,j) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [mix,avg,sum_mul,Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (μ.pos _))]
  simp only [mul_comm,mul_left_comm]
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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

variable {Q : ℕ} (μ : Law I) (b : I → Model Q)
theorem mean_uniform (mass : ∀ i, (b i).mass = (b i).cfg.good.card) (f : Test I Q) :
    meanOf μ b f = μ.ev fun i => (slice (b i).cfg.good).ev fun T => (fair (Q-2)).ev (tested b f i T) := by
  unfold meanOf
  apply congrArg μ.ev
  funext i
  have note {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq A] (S : Finset A) (d : Law B) (F : A → B → ℚ) :
      (∑ t ∈ S, d.ev (F t)) / S.card = (slice S).ev (fun t => d.ev (fun u => if t ∈ S then F t u else 0)) := by
    rw [←slice_ev S (fun t => d.ev (F t))]
    apply congrArg (slice S).ev
    funext t
    by_cases h : t ∈ S <;> simp [h,RootGame.const]
  rw [mass i]
  exact note (b i).cfg.good (fair (Q-2)) (f i)
theorem mean_avg (mass : ∀ i, (b i).mass = (b i).cfg.good.card)
    (f : Test I Q) (nn : ∀ i T t, 0 ≤ f i T t) :
    ENNReal.ofReal (meanOf μ b f:ℝ) =
      avg μ fun i => avg (slice (b i).cfg.good) fun T => avg (fair (Q-2)) fun t =>
        weighted f (select b i T) t := by
  have h (i T t) : 0 ≤ tested b f i T t := by
    unfold tested
    split; exact nn _ _ _; exact le_rfl
  have h' (i T) : 0 ≤ (fair (Q-2)).ev (tested b f i T) :=
    sum_nonneg fun t _ => mul_nonneg ((fair _).pos _) (h _ _ _)
  have h'' (i) : 0 ≤ (slice (b i).cfg.good).ev (fun T => (fair (Q-2)).ev (tested b f i T)) :=
    sum_nonneg fun T _ => mul_nonneg ((slice (b i).cfg.good).pos _) (h' _ _)
  rw [mean_uniform μ b mass,←avg_nonneg _ _ h'']
  apply congrArg (avg μ)
  funext i
  rw [←avg_nonneg _ _ (h' i)]
  apply congrArg (avg (slice (b i).cfg.good))
  funext T
  rw [←avg_nonneg _ _ (h i T)]
  apply congrArg (avg (fair (Q-2)))
  funext t
  unfold tested select
  split
  · rfl
  · exact (congrArg ENNReal.ofReal (Rat.cast_zero (α:=ℝ))).trans ENNReal.ofReal_zero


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
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

variable {Q L : ℕ} {w : Row} (ξ : Law E) (u : E → Supply) (emit : E → Starts → DigTab → I)
    (b : I → Model Q) (block : E × Table → MiddleBlock (Q-2) L w)


variable (S : E → Finset Table)
theorem reindex (mass : ∀ i, (b i).mass = (b i).cfg.good.card)
    (fib : ∀ e r H, (b (emit e r H)).cfg.good = S e)
    (salt : ∀ j, (config (block j).game).r0Dist = (u j.1).salt)
    (answer : ∀ j, (block j).dist = (u j.1).answer)
    (f : Test I Q) (nn : ∀ i T t, 0 ≤ f i T t) :
    ENNReal.ofReal (meanOf (inputs ξ u emit) b f:ℝ) =
      avg (mix ξ (fun e => slice (S e))) (fun j => billMap (block j) (pick emit b j) f) := by
  rw [mean_avg _ _ mass f nn,inputs_avg,mix_avg]
  apply congrArg (avg ξ)
  funext e
  simp only [fib]
  rw [commute (slice (S e)) _ _ (fun T r H => avg (fair (Q-2)) fun t =>
    weighted f (select b (emit e r H) T) t)]
  apply congrArg (avg (slice (S e)))
  funext T
  rw [commute (fair (Q-2)) _ _ (fun t r H => weighted f (select b (emit e r H) T) t)]
  simp only [billMap,pick,salt,answer]

open Strong2754.Split
def coins (ξ : Law E) (S : E → Finset Table) (Q : ℕ) : Law (Coin E Q) := together (mix ξ (fun e => slice (S e))) (fair (Q-2))
variable (tag : I → Table → Tape (Q-2) → Prop)
def groups (game : Coin E Q → Game _root_.Alias29.Digest.Answer)
    (A : Coin E Q → Adv Salt Message _root_.Alias29.Digest.Answer) (side : ℚ)
    (mass : ∀ i, (b i).mass = (b i).cfg.good.card)
    (fib : ∀ e r H, (b (emit e r H)).cfg.good = S e)
    (salt : ∀ j, (config (block j).game).r0Dist = (u j.1).salt)
    (answer : ∀ j, (block j).dist = (u j.1).answer)
    (same : ∀ j t, game (j,t) = (block j).game)
    (driver : ∀ j t, A (j,t) = (block j).player t)
    (matchData : ∀ e r H T, T ∈ (b (emit e r H)).cfg.good →
      (b (emit e r H)).cfg.Represents T r H (block (e,T)) ∧
      ∀ t, tag (emit e r H) T t → signal (block (e,T)).game ((block (e,T)).terminal t r H))
    (residual : meanOf (inputs ξ u emit) b (otherPart b tag) ≤ side) :
    IndexGroups (coins ξ S Q) game A Q L w (inputs ξ u emit) b side where
  J := E × Table
  finite := inferInstance
  outer := mix ξ (fun e => slice (S e))
  block := block
  ix j t := (j,t)
  separate := together_ev _ _
  same := same
  driver := driver
  tag := tag
  pick := pick emit b
  matched := matched_pick emit b block tag matchData
  reindex f nn := (reindex ξ u emit b block S mass fib salt answer f nn).le
  residual := residual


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
open Channel

variable {E : Type} [Fintype E] (ξ : Law E) (x : E → Scene) (Q : ℕ)
    (a : ∀ y, PhysicalData x Q y)
def tablesOf (y : InputAt E) : Model Q where
  cfg := sampled x Q y
  sk := (a y).sk
  oracle := (a y).oracle
  reward := (a y).reward
  rest := (sampled x Q y).residual Q (detected x Q y) (a y).fee
  remaining := (a y).remaining
  mass := (sampled x Q y).good.card
  covers := le_rfl
theorem exact_fee : otherPart (tablesOf x Q a) (detected x Q) = fun y => (a y).fee := by
  funext y T t
  exact (sampled x Q y).residual_exact Q (detected x Q y) (a y).fee T t
def support (e : E) := (x e).z.good
def residualMean := meanOf (draws ξ x) (tablesOf x Q a) (fun y => (a y).fee)
theorem groupsOf {L : ℕ} (perm : permitted (Q-2) L) (w : Row)
    (side : ℚ) (paid : residualMean ξ x Q a ≤ side) :
    Nonempty (Strong2754.Split.IndexGroups (coins ξ (support x) Q) (fun z => (x z.1.1).game)
      (publicDriver x Q) Q L w (draws ξ x) (tablesOf x Q a) side) := by
  let block := fun j : E × Table => (x j.1).pack (Q-2) j.2 L w perm
  refine ⟨groups ξ (fun e => (x e).supply) (fun e r H => (e,r,H)) (tablesOf x Q a)
    block (support x) (detected x Q) _ _ side ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    simp only [tablesOf]
  · intro e r H
    rfl
  · intro j
    exact congrArg (fun g => (config g).r0Dist) ((x j.1).game_eq (Q-2) j.2 L w perm)
  · intro j
    exact (x j.1).dist_eq (Q-2) j.2 L w perm
  · intro j t
    exact ((x j.1).game_eq (Q-2) j.2 L w perm).symm
  · intro j t
    exact (x j.1).driver_eq (Q-2) j.2 L w perm t
  · intro e r H T ht
    simp only [tablesOf,sampled,detected,block] at ht ⊢
    constructor
    · apply Scene.covered
      simp only [Config.good,Scene.useAt,Scene.capped,successes,mem_filter,mem_univ,true_and] at ht ⊢
      exact ht
    · exact fun t => ((x e).hit_iff (Q-2) T L w perm r H t).mp
  · rw [exact_fee]
    exact paid


end Joint
end Outer
end
end Uniform2754.Compiler.Tape
