import Uniform2754TransportBottomDriverOuterMeterAssembled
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
namespace Network
variable (x : Network) (Q : ℕ) (g : DigGame) (r : Starts) (H : DigTab)
    (sk : SecretKey) (oracle : Table → Hash) (U : Table)
def success :=
  let v := execute (oracle U) x.c.tp (count (after x.c.pg sk x.c.adv) 0) 0
  v.1 = true ∧ v.2 ≤ Q
structure Valid : Prop where
  consistent : ∀ budget p, x.seen budget U p → ∀ q, selectedRegion (physicalLayout (x.ss p).m p) q →
    ∀ k : Menu.Transport.Cell, addr q = k.val → oracle U q = BitVec.ofFin (U k)
  pk : evalWithAnswerFn (oracle U) (x.c.pg .keygen sk) = some x.c.pk
  floor : 3 ≤ calls (oracle U) (x.c.pg .keygen sk)
  low : ∀ m, 1 ≤ calls (oracle U) (x.c.pg .sign (sk,m))
theorem uncapped (ok : x.Valid sk oracle U) (h : x.success Q sk oracle U) :
    Passed (x.observed Q g r H) (x.cells g r H) Q sk oracle U := by
  refine ⟨?_,ok.pk,ok.floor,ok.low,?_⟩
  · -- keep `active` in the goal: elaborating a hypothesis of type
    -- `x.seen Q U p` as a term makes `whnf` enumerate the finset of tables.
    intro p
    rw [Network.seen_same]
    exact ok.consistent Q p
  change let v := execute (oracle U) x.c.tp (count (after x.c.pg sk (underCap x.c.adv (Q-2))) 0) 0
         v.1 = true ∧ v.2 ≤ Q
  rw [under_exact x.c.pg (oracle U) x.c.tp sk x.c.adv x.c.pk Q ok.pk ok.floor ok.low h]
  exact h
#print axioms uncapped
end Network
namespace Dispatch
variable {Q : ℕ} (x : Dispatch Q) (g : DigGame) (r : Starts) (H : DigTab)
    (sk : SecretKey) (oracle : Table → Hash)
def wins (U : Table) := (x.applyAt U).success Q sk oracle U
def reward (U : Table) := flag (x.wins sk oracle U)
theorem positive (R : Table) (k : Mask) (U : Table) (h : x.applyAt U = x.select R k)
    (ok : (x.applyAt U).Valid sk oracle U) (good : 0 < x.reward sk oracle U) :
    let v := x.select R k
    x.reward sk oracle U ≤ 1 ∧ Passed (v.observed Q g r H) (v.cells g r H) Q sk oracle U := by
  unfold reward flag at good ⊢
  split at good
  · rename_i e
    rw [if_pos e]
    exact ⟨le_rfl,by rw [←h]; exact Network.uncapped _ Q g r H sk oracle U ok e⟩
  exact (lt_irrefl _ good).elim
#print axioms positive
end Dispatch
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
