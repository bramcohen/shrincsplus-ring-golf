import Uniform2754OutsideTripleOverlapMarkerGap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Window
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_add size_pos orient size_mono size_succ)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option maxRecDepth 20000
variable {t j c b y n : ℕ} {k : Fin 3} {x r : Ticket} {a : Bucket n}

private theorem translateNine {d : ℕ} {f g : FrameOf} {x : Site} {u z : ℤ}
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

variable {e : Token} {i : Fin n}


theorem narrowNine {c : ℕ} {x y w : ℤ} (sm : c ≤ 8) (l : 0 ≤ x) (u : x < size c)
    (hit : Geometry.reaches (1024+x) (9-c) w)
    (yl : size 9 ≤ y) (yu : y ≤ 2*size 9)
    (eq : Geometry.same w (1024+y)) :
    x=0 ∧ 1025-size (8-c) ≤ y := by
  have span : 9-c=8-c+1 := by omega
  rw [span] at hit
  obtain ⟨z,a,b,h⟩ := Geometry.lift hit
  have r := size_mono (show 8-c ≤ 8 by omega)
  change size (8-c) ≤ 256 at r
  have nn := size_pos (8-c)
  have p := mul_le_mul_of_nonneg_left u.le (show 0 ≤ 2*size (8-c) by omega)
  rw [←size_succ,←size_add,show (8-c+1)+c=9 by omega] at p
  rw [size_succ] at p
  have q := mul_nonneg (show 0 ≤ 2*size (8-c) by omega) l
  have e : Geometry.same z (1024+y) := Eq.trans h eq
  unfold Geometry.same at e
  change 512 ≤ y at yl
  change y ≤ 2*512 at yu
  change _ ≤ 512 at p
  constructor
  · by_contra ne
    have pos := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) (show 0 ≤ 2*size (8-c) by omega)
    rw [mul_one] at pos
    omega
  omega

theorem noFutureNine (tok : e∈tokens) (left : e.2 < 2^e.1)
    (depth : e.1 < 9) (hit : At k t r e x) (future : t < j)
    (bound : y ≤ 2^c) (next : At k j r (c,y) x) :
    t+10 ≤ j+c ∨ (t+9=j+c ∧ e.2=0 ∧
      ∃ w : ℤ, 1025-size (8-e.1) ≤ w ∧ w ≤ 1024 ∧
      (firstFrame k r t).atSite 9 ((Event.path k x).site (t+1+9)) (1024+w)) := by
  have lower := noFutureMark tok left depth hit future bound next
  by_cases late : t+10 ≤ j+c
  · exact Or.inl late
  right
  refine ⟨by omega,?_⟩
  obtain ⟨d,rfl⟩ : ∃ d,j=t+d := ⟨j-t,by omega⟩
  have ld : 1 ≤ d := by omega
  obtain ⟨u,lu,hu,src⟩ := Ahead.siblingLift (t:=t) ld rfl k r
  have atLater : (firstFrame k r (t+d)).atSite c ((Event.path k x).site (t+1+(d+c))) (1024+(y:ℤ)) := by
    rw [show t+1+(d+c)=t+d+1+c by omega]
    exact next.2.2
  obtain ⟨w,l,h,site⟩ := translateNine (g:=firstFrame k r (t+d)) (by omega) src atLater
    (by omega) (by unfold size;exact_mod_cast bound) lu hu
  have z : (e.2:ℤ) < size e.1 := by unfold size;exact_mod_cast left
  have mark : (firstFrame k r t).marker (solo k x) (t+1) e.1 e.2 () :=
    ⟨by omega,z.le,hit.2.2⟩

  have nine : d+c=9 := by omega
  rw [nine] at l h site
  have flight := FrameOf.advanceSite mark.2.2 (9-e.1)
  rw [show e.1+(9-e.1)=9 by omega] at flight
  have res := narrowNine (c:=e.1) (by omega) mark.1 z flight l h site
  exact ⟨by exact_mod_cast res.1,w,res.2,h,site⟩
#print axioms noFutureNine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
