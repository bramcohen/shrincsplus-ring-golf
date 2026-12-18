import Uniform2754TransportBottomDriverOuterPhysicalMeasured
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
namespace Services.Dispatch
attribute [local irreducible] frame opening
variable {Q : ℕ} (x : Dispatch Q) (g : DigGame) (r : Starts) (h : DigTab)
structure Retained where
  sk : SecretKey
  oracle : Table → Hash
  keep : Table → Prop
  fee : Table → Tape (Q-2) → ℚ
  nn : ∀ U d, 0 ≤ fee U d
  valid : ∀ U, x.wins sk oracle U ∧ keep U → (x.applyAt U).Valid sk oracle U
  compare : ∀ R k,
    let S : Finset Table := chunk x.status R k
    let v := x.select R k
    let c := v.observed Q g r h
    let ss := v.cells g r h
    ∀ T ∈ S, ∀ d : Tape (Q-2), ∀ W ∈ S, Coupled c ss T d W → ¬x.tag g r h T d →
      fee T d < 1 → x.wins sk oracle W ∧ keep W →
      OutsideOK c ss T d sk (oracle W) ∧ ¬ Certified c ss Q sk oracle T d W
def keptReward (a : x.Retained g r h) (U : Table) := flag (x.wins a.sk a.oracle U ∧ a.keep U)
def keptRecord (a : x.Retained g r h) : x.Record g r h where
  sk := a.sk
  oracle := a.oracle
  reward := x.keptReward g r h a
  fee := a.fee
  active := by
    intro R k
    have cmp := a.compare R k
    have un := x.uniform R k
    dsimp only at cmp un ⊢
    generalize chunk x.status R k = S at cmp un ⊢
    have hit (U) (z : ℚ) (nz : 0 ≤ z) (p : z < x.keptReward g r h a U) :
        z < 1 ∧ x.wins a.sk a.oracle U ∧ a.keep U := by
      unfold keptReward flag at p
      split at p
      · exact ⟨p,by assumption⟩
      exact (not_lt_of_ge nz p).elim
    right
    refine ⟨fun U _ => a.nn U,?_,?_,?_⟩
    · intro U hU p
      have win := (hit U 0 le_rfl p).2
      have same : x.keptReward g r h a U = x.reward a.sk a.oracle U := by
        unfold keptReward reward flag
        rw [if_pos win,if_pos win.1]
      rw [same] at p ⊢
      exact x.positive g r h a.sk a.oracle R k U (un U hU) (a.valid U win) p
    · intro T t d W w cp n p
      obtain ⟨lo,b⟩ := hit W _ (a.nn T d) p
      exact (cmp T t d W w cp n lo b).1
    intro T t d W w cp n p
    obtain ⟨lo,b⟩ := hit W _ (a.nn T d) p
    exact (cmp T t d W w cp n lo b).2
#print axioms keptRecord
end Services.Dispatch
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
