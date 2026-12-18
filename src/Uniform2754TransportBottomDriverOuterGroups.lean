import Uniform2754TransportBottomDriverOuterIndex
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
#print axioms groups

end Outer
end
end Uniform2754.Compiler.Tape
