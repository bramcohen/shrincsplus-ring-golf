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
variable (n : ℕ)
def Covered : Prop := ∀ R k, (∀ U ∈ chunk mask R k, f U ≤ 0) ∨
  ∃ (sz : Sizes) (c : Common sz) (ss : Place → Spec sz) (b : Table),
    (∀ U ∈ surroundings R, actualMask c ss U = k ↔ mask R U = k) ∧
    ∀ U ∈ chunk mask R k, f U ≤ (fair n).ev (fun d => combined c ss U d b)
theorem global_bound (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1)
    (nn : 0 ≤ cost x n) (ok : Covered mask f n) :
    (counting Table).ev f ≤ cost x n := by
  apply total mask
  intro R k
  rcases ok R k with idle | ⟨sz,c,ss,b,active,cover⟩
  · exact (sum_nonpos idle).trans (mul_nonneg (Nat.cast_nonneg _) nn)
  have he : accepted R c ss k = chunk mask R k := by
    ext U
    simp only [accepted,chunk,sliceGood,mem_filter]
    exact and_congr_right (active U)
  have h := joint_budget c ss b R k n x hx lo hi
  dsimp only at h
  rw [he] at h
  exact (sum_le_sum cover).trans h
#print axioms global_bound
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
