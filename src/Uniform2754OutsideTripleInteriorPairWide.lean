import Uniform2754OutsideTripleInteriorPair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Window
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_add size_pos orient)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {t j c b y n : ℕ} {k : Fin 3} {x r : Ticket} {a : Bucket n}

private theorem translateWide {d : ℕ} {f g : FrameOf} {x : Site} {u z : ℤ}
    (age : c ≤ 8) (src : f.atSite d g.site u)
    (hit : g.atSite c x (1024+z)) (l : 0 ≤ z) (h : z ≤ size c)
    (lo : size d ≤ u) (hi : u < 2*size d) :
    ∃ w, size (d+c) ≤ w ∧ w ≤ 2*size (d+c) ∧ f.atSite (d+c) x (1024+w) := by
  let v := if f.reverse = g.reverse then z else size c-z
  have lv : 0 ≤ v := by unfold v;split <;> omega
  have hv : v ≤ size c := by unfold v;split <;> omega
  have nn : 0 ≤ size c := by have := size_pos c;omega
  refine ⟨size c*u+v,?_,?_,?_⟩
  · rw [size_add,mul_comm]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left lo nn) lv
  · have p := mul_le_mul_of_nonneg_left (show u+1 ≤ 2*size d by omega) nn
    rw [mul_add,mul_one,mul_left_comm,mul_comm (size c) (size d),←size_add] at p
    omega
  unfold v
  unfold FrameOf.atSite Geometry.same orient at *
  rw [size_add,mul_comm (size d),mul_assoc]
  cases a : f.reverse <;> cases b : g.reverse <;> interval_cases c <;>
    simp [a,b,size] at hit src ⊢ <;> omega

theorem pairWide (dpos : t < j) (gap : j+c ≤ t+8+b)
    (lo : b ≤ 1) (hi : y ≤ 2^c) (from0 : At k t r (0,b) x) (next : At k j r (c,y) x) :
    False := by
  let d := j-t
  have ld : 1 ≤ d := by unfold d;omega
  have eq : j=t+d := by unfold d;omega
  obtain ⟨u,lu,hu,src⟩ := Ahead.siblingLift ld eq k r
  have atLater : (firstFrame k r j).atSite c ((Event.path k x).site (t+1+(d+c))) (1024+(y:ℤ)) := by
    rw [show t+1+(d+c)=j+1+c by omega]
    exact next.2.2
  obtain ⟨w,l,h,site⟩ := translateWide (g:=firstFrame k r j) (by omega) src atLater
    (by omega) (by unfold size; exact_mod_cast hi) lu hu
  have mark : (firstFrame k r t).marker (solo k x) (t+1) 0 b () :=
    ⟨by omega,by change (b:ℤ) ≤ 1;omega,from0.2.2⟩
  by_cases e : d+c ≤ 8
  · rcases Overlap.collides (by omega) e (by omega) mark l h site with ⟨u,_,_⟩|⟨u,_,_⟩ <;> omega
  have nine : d+c=9 := by omega
  have one : b=1 := by omega
  rw [nine] at l h site
  rw [one] at mark
  obtain ⟨z,s,q,u⟩ := Geometry.lift (FrameOf.advanceSite mark.2.2 (8+1))
  have p : Geometry.same z (1024+w) := Eq.trans u site
  norm_num [Geometry.same,size] at s q p l h
  omega

#print axioms pairWide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
