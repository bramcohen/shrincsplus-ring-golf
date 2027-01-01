import Uniform2752LargeFirstReadClose
import Uniform2752LargeFirstBoundaryFrame
import Uniform2752LargeSweepOrdinary

/-! The target and every supported ordinary or first marker have
a common origin at most nine turns earlier. This leaves a gap of
at least 512 in either direction around the center. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem placed_distant (w : Path) (t i z : ℕ) (hit : placed w t i z) (age : i ≤ 9) :
    distant w (t+i) z := by
  obtain ⟨x,hx,eq⟩ := hit
  have pow : 2^i ≤ 512 := Nat.pow_le_pow_right (by decide) age
  have bound := small i (read w t i)
  refine ⟨1024+x-encode i (read w t i),by omega,by omega,?_⟩
  rw [eq,position,Nat.mod_add_mod]
  congr 1
  omega

theorem distant_ne (w : Path) (t z : ℕ) (far : distant w t z) :
    ¬ Rank.adjacent w t z := by
  obtain ⟨b,lo,hi,eq⟩ := far
  exact fun close => Rank.adjacent_ne close (by omega : 2 ≤ b) (by omega) eq

namespace BoundaryFrame

theorem placed_first (w : Path) (j i : ℕ) (y : Site) (x : ℤ)
    (hx : 0 ≤ x) (le : x ≤ size i) (mark : (frame w j).atSite i y (1024+x)) :
    placed w j (i+1) y.val := by
  have a := step_mul (w.site j) (!(w.dir j)) (2^i)
  have e : size i * ((Sibling w j).val : ℤ) = (((Sibling w j).val * 2^i : ℕ) : ℤ) := by
    unfold size
    push_cast
    ring
  have pow : size i = ((2^i : ℕ) : ℤ) := by simp [size]
  unfold frame FrameOf.atSite at mark
  simp only [Geometry.same,Geometry.orient] at mark
  rw [e] at mark
  simp only [pow] at mark le
  unfold Sibling at mark
  refine ⟨if w.dir j then x.toNat else 2*2^i-x.toNat,?_,?_⟩
  · rw [pow_succ]; split <;> omega
  rw [pow_succ,← Nat.mul_assoc,Nat.mul_right_comm _ (2^i) 2,Nat.mul_comm _ 2]
  cases h : w.dir j <;>
    simp only [h,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
      Bool.false_eq_true,if_true,if_false,zero_mul,one_mul] at mark a ⊢ <;> omega

theorem distant_first (w : Path) (j i : ℕ) (y : Site) (x : ℤ) (age : i ≤ 8)
    (hx : 0 ≤ x) (le : x ≤ size i) (mark : (frame w j).atSite i y (1024+x)) :
    distant w (j+1+i) y.val := by
  rw [show j+1+i = j+(i+1) by omega]
  exact placed_distant _ _ _ _ (placed_first w j i y x hx le mark) (by omega)

#print axioms placed_first
#print axioms distant_first
end BoundaryFrame
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
