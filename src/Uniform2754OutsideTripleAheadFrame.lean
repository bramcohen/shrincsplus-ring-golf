import Uniform2754OutsideTripleOverlapPrice
import Uniform2754OutsideTripleAhead
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Ahead
open Finset Contacts Batch Repair Function
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size orient size_add size_succ size_pos size_mono)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
variable {k : Fin 3} {t d j c : ℕ} {r : Ticket} {y z : ℤ}

theorem siblingLift (ld : 1 ≤ d) (eq : j=t+d) (k : Fin 3) (r : Ticket) :
    ∃ y : ℤ, size d ≤ y ∧ y < 2*size d ∧
      (firstFrame k r t).atSite d (Sibling (Event.path k r) j) y := by
  obtain ⟨m,rfl⟩ : ∃ m, d=m+1 := ⟨d-1,by omega⟩
  obtain ⟨u,l,h,a⟩ := Triple.cone (anchor k r t) m
  let f := firstFrame k r t
  let b := !(Event.path k r).dir j
  have p := f.stepSite a (f.turnBit b)
  rw [unturn,show t+1+m=j by omega] at p
  refine ⟨2*(u:ℤ)+((f.turnBit b).toNat:ℤ),?_,?_,p⟩
  · have lu : size m ≤ u := by unfold size;exact_mod_cast l
    rw [size_succ];omega
  have hu : (u:ℤ) < size (m+1) := by unfold size; exact_mod_cast h
  have b1 : ((f.turnBit b).toNat:ℤ) ≤ 1 := by cases f.turnBit b <;> decide
  omega

/-- Translate a mandatory marker to the older sibling's coordinates.
Reversing the frame sends coordinate x to 2^c−x, including both endpoints. -/
theorem transport {f g : FrameOf} {x : Site} (age : c ≤ 1) (src : f.atSite d g.site y)
    (hit : g.atSite c x (1024+z)) :
    f.atSite (d+c) x (1024+((size c)*y+
      (if f.reverse = g.reverse then z else size c-z))) := by
  unfold FrameOf.atSite Geometry.same orient at *
  rw [size_add,mul_comm (size d),mul_assoc]
  cases a : f.reverse <;> cases b : g.reverse <;> interval_cases c <;>
    simp [a,b,size] at hit src ⊢ <;> omega

theorem translated {f g : FrameOf} {x : Site} (age : c ≤ 1) (src : f.atSite d g.site y)
    (hit : g.atSite c x (1024+z)) (l : 0 ≤ z) (h : z ≤ size c)
    (lo : size d ≤ y) (hi : y < 2*size d) :
    ∃ w, size (d+c) ≤ w ∧ w ≤ 2*size (d+c) ∧
      (w=size (d+c) → y=size d) ∧ (w=2*size (d+c) → y+1=2*size d) ∧
      f.atSite (d+c) x (1024+w) := by
  refine ⟨_,?_,?_,?_,?_,transport age src hit⟩ <;>
    interval_cases c <;> simp only [Nat.add_zero,size_succ] at * <;>
    norm_num [size] at * <;> split <;> omega

#print axioms translated
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Ahead
