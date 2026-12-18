import Uniform2754OutsideTripleOverlapMarker
import Uniform2754OutsideTripleOverlapPostRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Window
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_add size_pos orient size_mono size_succ)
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

variable {e : Token} {i : Fin n}

private theorem farToken (paid : ClassAt k t r false x) (tok : e ∈ tokens) (a : At k t r e x) :
    e.1 = 9 ∧ e.2 ≤ 255 := by
  obtain ⟨u,v⟩ := (mem_tokens _).mp tok
  rcases e with ⟨i,j⟩
  dsimp only at *
  have mark := a.2.2
  let p := Event.tapes k (fun _ : Fin 1 => x)
  have startAt : (firstFrame k r t).atSite 0 (p.pos 0 (t+1+0)) (1024+(2:ℤ)) := paid
  cases i with
  | zero =>
    have eq : Geometry.same (1024+(2:ℤ)) (1024+j) := Eq.trans (Eq.symm startAt) mark
    norm_num [Geometry.same] at eq v
    omega
  | succ i =>
    have q := FrameOf.advanceSite (f:=firstFrame k r t) (p:=p) (t:=t+1) (a:=0) startAt (i+1)
    rw [Nat.zero_add] at q
    obtain ⟨z,l,h,g⟩ := Geometry.lift q
    have eq : Geometry.same z (1024+j) := Eq.trans g mark
    have s := size_mono (show i ≤ 8 by omega)
    change size i ≤ 256 at s
    have jj : (j:ℤ) ≤ size (i+1) := by unfold size; exact_mod_cast v
    rw [size_succ] at jj
    have := size_pos i
    unfold Geometry.same at eq
    by_cases small : i ≤ 7
    · have d := size_mono small
      change size i ≤ 128 at d
      omega
    omega

theorem noAtTime (tok : e∈tokens) (left : e.2 < 2^e.1)
    (depth : e.1 < 9) (hit : At k t r e (a i))
    (used : Used (Event.tapes k a) (Event.path k r) (t+1) i) : False := by
  rcases classify (k:=k) (r:=r) (x:=a i) (t:=t) (usedAlias _ _ used) with near|far
  · rw [nearToken near tok hit] at left
    exact (by decide : ¬ (0,1).2 < 2^(0,1).1) left
  have h := (farToken far tok hit).1
  omega

theorem noFutureMark (_tok : e∈tokens) (left : e.2 < 2^e.1)
    (depth : e.1 < 9) (hit : At k t r e x) (future : t < j)
    (bound : y ≤ 2^c) (next : At k j r (c,y) x) : t+9 ≤ j+c := by
  by_contra! bad
  obtain ⟨d,rfl⟩ : ∃ d,j=t+d := ⟨j-t,by omega⟩
  have ld : 1 ≤ d := by omega
  obtain ⟨u,lu,hu,src⟩ := Ahead.siblingLift (t:=t) ld rfl k r
  have atLater : (firstFrame k r (t+d)).atSite c ((Event.path k x).site (t+1+(d+c))) (1024+(y:ℤ)) := by
    rw [show t+1+(d+c)=t+d+1+c by omega]
    exact next.2.2
  obtain ⟨w,l,h,site⟩ := translateWide (g:=firstFrame k r (t+d)) (by omega) src atLater
    (by omega) (by unfold size;exact_mod_cast bound) lu hu
  have z : (e.2:ℤ) < size e.1 := by unfold size;exact_mod_cast left
  have mark : (firstFrame k r t).marker (solo k x) (t+1) e.1 e.2 () :=
    ⟨by omega,z.le,hit.2.2⟩
  rcases Overlap.collides (by omega) (by omega) depth.le mark l h site with ⟨age,v,_⟩|⟨age,_⟩
  · rw [age] at z
    exact z.ne v
  omega

theorem oldPin (tok : e∈tokens) (hit : At k t r e x)
    (pre : j+2 ≤ t) (age : c≤1) (hy : y≤2^c) (pin : At k j r (c,y) x) :
    (t+e.1=j+9 ∧ y=0) ∨ j+10≤t+e.1 := by
  by_cases late : j+10≤t+e.1
  · exact Or.inr late
  obtain ⟨d,rfl⟩ : ∃ d,t=j+d := ⟨t-j,by omega⟩
  have ld : 1 ≤ d := by omega
  obtain ⟨u,lu,hu,src⟩ := Ahead.siblingLift (t:=j) ld rfl k r
  have atLater : (firstFrame k r (j+d)).atSite e.1 ((Event.path k x).site (j+1+(d+e.1))) (1024+(e.2:ℤ)) := by
    rw [show j+1+(d+e.1)=j+d+1+e.1 by omega]
    exact hit.2.2
  obtain ⟨w,l,h,site⟩ := translateWide (g:=firstFrame k r (j+d)) (by omega) src atLater
    (by omega) (by unfold size; exact_mod_cast ((mem_tokens e).mp tok).2) lu hu
  have mark : (firstFrame k r j).marker (solo k x) (j+1) c y () :=
    ⟨by omega,by unfold size;exact_mod_cast hy,pin.2.2⟩
  by_cases short : d+e.1 ≤ 8
  · rcases Overlap.collides (by omega) short (by omega) mark l h site with ⟨eq,_,_⟩|⟨eq,_⟩ <;> omega
  have nine : d+e.1=9 := by omega
  rw [nine] at l h site
  refine Or.inl ⟨by omega,?_⟩
  obtain ⟨z,zl,zh,flight⟩ := FrameOf.advanceSite mark.2.2 (9-c)
  rw [show c+(9-c)=9 by omega] at flight
  have eq : Geometry.same (size (9-c)*(1024+y)+z) (1024+w) := Eq.trans flight site
  interval_cases c <;> norm_num [Geometry.same,size] at eq l h hy zh <;> interval_cases y <;> norm_num at eq <;> omega

theorem clearLeft (D : Traffic n) (live : D.Live k r a)
    (tok : e∈tokens) (left : e.2 < 2^e.1) (depth : e.1 < 9) (hit : At k t r e (a i)) :
    (∀ j∈D.times i ∪ D.starts i, j+D.toSchedule.span (t+e.1) i ≤ t+e.1 ∨ t+10 ≤ j) ∧
    (∀ j∈D.centers i, j+D.toSchedule.span (t+e.1) i ≤ t+1+e.1 ∨ t+10 ≤ j) := by
  apply D.freeMarker live tok left depth hit
  constructor
  · intro h
    rcases live.visit i _ h with used|cent
    · exact noAtTime tok left depth hit used
    have h := oldCenter tok hit le_rfl (live.center i _ cent)
    omega
  exact fun h => noAtTime tok left depth hit (live.land i _ h).1

#print axioms clearLeft
#print axioms oldPin
#print axioms noFutureMark
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
