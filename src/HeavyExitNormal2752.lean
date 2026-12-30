import Uniform2752LargeSweepOrdinary
import Uniform2752LargeSweepExit
import Uniform2752LargeSweepIncoming

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

open _root_.Short2755.Primary.RootGame.Alias29.Contacts

def adjacentRelease (p : Path) (d : Leg) :=
  ∃ x ≤ 2, (d.src+1) % 2049 = ((p.site d.finish).val + x) % 2049

theorem release_frame (p : Path) (d : Leg) (adj : adjacentRelease p d)
    (dest : normalTarget p d.start d.dst) (live : d.finish ≤ d.start)
    (short : d.start-d.finish ≤ 9) : d.exitFrame := by
  obtain ⟨x,hx,src⟩ := adj
  obtain ⟨a,g,h,eq,hg⟩ := dest
  by_cases le : d.finish ≤ a
  · have shifted := placed_shift p a g d.dst h d.finish le
    rw [show a-d.finish+g = d.start-d.finish by omega] at shifted
    obtain ⟨y,hy,dst⟩ := shifted
    have : 2^(d.start-d.finish) ≤ (512 : ℕ) := Nat.pow_le_pow_right (by decide) short
    have one : 0 < (2:ℕ)^(9-(d.start-d.finish)) := by positivity
    exact ⟨_,x,1024+y,src,by rw [dst,add_assoc],by omega,by omega,by omega⟩
  obtain ⟨y,hy,dst⟩ := h
  have hi : 2^g ≤ (512 : ℕ) := Nat.pow_le_pow_right (by decide) hg
  have bits : bitWord p a (d.finish-a) < 2^(d.finish-a) := small _ _
  have bd : (2:ℕ)^(d.finish-a) ≤ 2^(9-(d.start-d.finish)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨(p.site a).val*2^(d.finish-a),bitWord p a (d.finish-a)+x,1024+y,
    ?_,?_,by omega,by omega,by omega⟩
  · have e := position p a (d.finish-a)
    rw [Nat.add_sub_of_le (by omega : a ≤ d.finish)] at e
    rw [src,e,Nat.mod_add_mod,add_assoc]
  rw [dst,mul_assoc,← pow_add,show d.finish-a+(d.start-d.finish)=g by omega,add_assoc]

theorem release_low (p : Path) (d : Leg) (adj : adjacentRelease p d)
    (z : Bool) (dest : if z then distant p d.start d.dst else normalTarget p d.start d.dst)
    (ne : d.delta ≠ 0) : (if z then 9 else 10) ≤ d.lag := by
  obtain ⟨live,_,hit⟩ := d.support ne
  cases z
  · change 10 ≤ d.start-d.finish
    exact le_of_eq (exit_lag d (release_frame p d adj dest live.le) ne).symm
  change 9 ≤ d.start-d.finish
  obtain ⟨x,hx,src⟩ := adj
  obtain ⟨y,lo,hi,dst⟩ := distant_shift p d.start d.dst d.finish dest live.le
  by_contra h
  exact guard_exit src hx dst lo hi (small _ _) (by omega) hit

#print axioms release_frame
#print axioms release_low
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
