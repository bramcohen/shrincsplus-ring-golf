import Uniform2754TransportBottomDriverOuterMeterDispatch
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
namespace Services
attribute [local irreducible] frame opening
variable {Q : ℕ}
namespace Dispatch
def fixed (Q : ℕ) (v : Network) : Dispatch Q where
  select _ _ := v
  exterior _ _ _ _ := rfl
  consistent _ _ _ _ := rfl
variable (x : Dispatch Q) (g : DigGame) (r : Starts) (h : DigTab)
structure Record where
  sk : SecretKey
  oracle : Table → Hash
  reward : Table → ℚ
  fee : Table → Tape (Q-2) → ℚ
  active : ∀ R k,
    let S : Finset Table := chunk x.status R k
    let v := x.select R k
    (∀ U ∈ S, reward U ≤ 0 ∧ 0 ≤ feeMean Q fee U) ∨
      SignalEvents (v.observed Q g r h) (v.cells g r h) Q sk oracle S reward fee (x.tag g r h)
def trial (b : x.Record g r h) : Trial Q x.applyAt g r h where
  sk := b.sk
  oracle := b.oracle
  reward := b.reward
  fee := b.fee
  tag := x.tag g r h
  mask := x.status
  active := by
    intro R k
    rcases b.active R k with idle|paid
    · exact Or.inl idle
    exact Or.inr ⟨x.select R k, x.uniform R k,x.exact_mask g r h R k,paid⟩
#print axioms trial
end Dispatch
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
