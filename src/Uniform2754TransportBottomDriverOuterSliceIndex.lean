import Uniform2754TransportBottomDriverOuterSliceAvg
namespace Uniform2754.Compiler.Tape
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
noncomputable section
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
#print axioms reindex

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
#print axioms groups


end Joint
end Outer
end
end Uniform2754.Compiler.Tape
