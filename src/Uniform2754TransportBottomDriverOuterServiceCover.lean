import Uniform2754TransportBottomDriverOuterServiceJoint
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
abbrev Mask := Place → Prop
variable (mask : Table → Table → Mask) (f : Table → ℚ)
def chunk (R : Table) (k : Mask) := sliceGood (surroundings R) (mask R) k
theorem partition {X Y : Type} [DecidableEq X] [DecidableEq Y] (s : Finset X) (m : X → Y) (g : X → ℚ)
    (cap : ℚ) (each : ∀ k, let a := s.filter (fun i => m i = k)
      (∑ i ∈ a, g i) ≤ a.card * cap) : (∑ i ∈ s, g i) ≤ cap * s.card := by
  apply sum_classes _ (fun a => ∃ k, a = s.filter (fun i => m i = k))
  · intro i
    constructor
    · intro h; exact ⟨_,⟨m i,rfl⟩,mem_filter.mpr ⟨h,rfl⟩⟩
    rintro ⟨_,⟨k,rfl⟩,h⟩; exact (mem_filter.mp h).1
  · rintro _ ⟨k,rfl⟩ _ ⟨j,rfl⟩ i h g
    rw [(mem_filter.mp h).2.symm.trans (mem_filter.mp g).2]
  rintro _ ⟨k,rfl⟩
  rw [mul_comm]
  exact each k
theorem total (cap : ℚ) (each : ∀ R k, let S := chunk mask R k
    (∑ U ∈ S, f U) ≤ S.card * cap) : (counting Table).ev f ≤ cap := by
  have h : (∑ U ∈ univ.filter (fun _ : Table => True), f U) ≤
      cap * (univ.filter (fun _ : Table => True)).card := by
    apply exterior_bound
    intro R
    simp only [filter_true]
    exact partition (surroundings R) (mask R) f cap (each R)
  simp only [filter_true,card_univ] at h
  rw [counting_ev]
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr h
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
