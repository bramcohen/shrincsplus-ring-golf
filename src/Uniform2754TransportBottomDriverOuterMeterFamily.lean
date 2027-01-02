import Uniform2754TransportBottomDriverOuterMeterPayable
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
section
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
attribute [local irreducible] frame opening
structure Trial (Q : ℕ) (x : Table → Network) (g : DigGame) (r : Starts) (H : DigTab) where
  sk : SecretKey
  oracle : Table → Hash
  reward : Table → ℚ
  fee : Table → Tape (Q-2) → ℚ
  tag : Table → Tape (Q-2) → Prop
  mask : Table → Table → Mask
  active : ∀ R k, let S : Finset Table := chunk mask R k
    (∀ U ∈ S, reward U ≤ 0 ∧ 0 ≤ feeMean Q fee U) ∨
    ∃ v : Network, (∀ U ∈ S, x U = v) ∧
      accepted R (v.observed Q g r H) (v.cells g r H) k = S ∧
      SignalEvents (v.observed Q g r H) (v.cells g r H) Q sk oracle S reward fee tag
namespace Trial
variable {Q : ℕ} {x : Table → Network} {g : DigGame} {r : Starts} {H : DigTab}
  (t : Trial Q x g r H)
def due (U : Table) := (x U).due Q g r H t.tag U
theorem witnessed : Witnessed t.mask t.reward (feeMean Q t.fee) t.due Q := by
  intro R k
  have hr := t.active R k
  dsimp only at hr ⊢
  generalize chunk t.mask R k = S at hr ⊢
  rcases hr with idle|⟨v,e,keep,b⟩
  · left
    intro U hu
    obtain ⟨lo,hi⟩ := idle U hu
    exact sub_nonpos.mpr ((sub_nonpos.mpr (lo.trans hi)).trans ((x U).nonnegative Q g r H t.tag U))
  right
  refine ⟨⟨v.sz,v.observed Q g r H,v.cells g r H,Network.baseTable,t.sk,t.oracle,
    t.fee,t.tag,b,fun _ _ => le_rfl,?_⟩,keep⟩
  intro U hu
  unfold due
  rw [e U hu]
  exact le_rfl
#print axioms witnessed
end Trial
end Services
end Joint
end Outer
end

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
attribute [local irreducible] frame opening
structure Family (E : Type) (Q : ℕ) where
  x : E → Table → Network
  game : E → DigGame
  ans : E → ProbComp (Option _root_.Alias29.Digest.Answer)
  same : ∀ e, 𝒮[accDist (config (game e))] = 𝒮[ans e]
  quiet : ∀ e, (game e).oth = pure false
  trial : ∀ e r H, Trial Q (x e) (game e) r H
  trigger : ∀ e U r H L, permitted (Q-2) L → ∀ d, (trial e r H).tag U d →
    let v := x e U
    alarm (v.start (Q-2)) v.specs U Q d (v.feed (Q-2) U) (game e) r H L
namespace Family
variable {E : Type} {Q : ℕ} (a : Family E Q)
def audit : Audit E (InputAt E) Q where
  supply e := ⟨(config (a.game e)).r0Dist,a.ans e⟩
  emit e r H := (e,r,H)
  block e U := (a.x e U).machine (Q-2) U
  mask i := (a.trial i.1 i.2.1 i.2.2).mask
  reward i := (a.trial i.1 i.2.1 i.2.2).reward
  side i := feeMean Q (a.trial i.1 i.2.1 i.2.2).fee
  main i := (a.trial i.1 i.2.1 i.2.2).due
  accepted i := (a.trial i.1 i.2.1 i.2.2).witnessed

theorem rated (L : ℕ) (perm : permitted (Q-2) L) : a.audit.rated a.game L := by
  refine ⟨?_,?_,fun _ => rfl,a.same,a.quiet,?_⟩
  · intro y U
    exact (a.x y.1 U).nonnegative Q (a.game y.1) y.2.1 y.2.2 (a.trial y.1 y.2.1 y.2.2).tag U
  · intro e U
    exact (a.x e U).capped Q U L perm
  intro e U r H
  exact (a.x e U).payable Q (a.game e) r H (a.trial e r H).tag U L perm (a.trigger e U r H L perm)
#print axioms rated
end Family
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
