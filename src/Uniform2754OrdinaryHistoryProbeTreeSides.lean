import Uniform2754OrdinaryHistoryProbeTreeSigned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree

theorem live (x : Leaves) : (wire x).1=true ↔ (paths x).Nonempty := by
  induction x with
  | leaf b => cases b <;> simp [wire,paths]
  | node x y ix iy =>
    simp only [wire,glue,Bool.or_eq_true,ix,iy,paths,extend,union_nonempty,map_nonempty]

def reach (x : Leaves) (r : Bool) := if r then (wire x).2.2 else (wire x).2.1
def side (r : Bool) (d : ℕ) (X : SetOfPaths) :=
  ∃ t : List Bool,List.replicate d r ++ t ∈ X

theorem reaches (x : Leaves) (r : Bool) (d : ℕ) :
    d < reach x r ↔ side r (d+1) (paths x) := by
  induction x generalizing d with
  | leaf s =>
    cases s <;> simp [wire,paths,reach,side,List.replicate_succ]
  | node x y ix iy =>
    have k : side r (d+1) (paths (.node x y)) ↔
        side r d (paths (if r then y else x)) := by
      cases r <;> simp [side,List.replicate_succ,paths,memExtend]
    rw [k]
    have step (a : Leaves) (ih : ∀ e,e < reach a r ↔ side r (e+1) (paths a)) :
        d < reach a r + (wire a).1.toNat ↔ side r d (paths a) := by
      cases d with
      | zero =>
        have e : side r 0 (paths a) ↔ (paths a).Nonempty := by simp [side,Finset.Nonempty]
        rw [e,←live]
        cases h : (wire a).1 with
        | true => simp
        | false =>
          have t : reach a r=0 := by
            by_contra! u
            obtain ⟨z,hz⟩ := (ih 0).mp (by omega)
            have y := (live a).mpr ⟨_,hz⟩
            simp [h] at y
          simp [t]
      | succ d =>
        rw [←ih]
        cases h : (wire a).1 with
        | true => simp
        | false =>
          have t : reach a r=0 := by
            by_contra! u
            obtain ⟨z,hz⟩ := (ih 0).mp (by omega)
            have y := (live a).mpr ⟨_,hz⟩
            simp [h] at y
          simp [t]
    cases r with
    | false => exact step x ix
    | true => exact step y iy
#print axioms reaches
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
