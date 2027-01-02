import Uniform2754TransportBottomDriverOuterMeterStamp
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
structure Dispatch (Q : ℕ) where
  select : Table → Mask → Network
  exterior : ∀ R U, (∀ l, ¬LocalKey l → U l = R l) → ∀ k, select U k = select R k
  consistent : ∀ R U, (∀ l, ¬LocalKey l → U l = R l) → ∀ k,
    (select R k).seen Q U = (select R (fun _ => False)).seen Q U
namespace Dispatch
variable {Q : ℕ} (x : Dispatch Q)
def status (R : Table) := (x.select R (fun _ => False)).seen Q
def applyAt (U : Table) := x.select U (x.status U U)
theorem uniform (R : Table) (k : Mask) (U : Table)
    (mem : U ∈ chunk x.status R k) : x.applyAt U = x.select R k := by
  simp only [chunk,sliceGood,mem_filter,status,surroundings_mem] at mem
  unfold applyAt status
  simp only [x.exterior R U mem.1,mem.2]
variable (g : DigGame) (r : Starts) (h : DigTab)
theorem exact_mask (R : Table) (k : Mask) :
    let v := x.select R k
    accepted R (v.observed Q g r h) (v.cells g r h) k = chunk x.status R k := by
  ext U
  simp only [accepted,chunk,sliceGood,mem_filter,status,surroundings_mem]
  exact and_congr_right (fun hU => by rw [Network.seen_same,x.consistent R U hU])
def tag (U : Table) := (x.applyAt U).tag Q g r h U
#print axioms uniform
#print axioms exact_mask
end Dispatch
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
