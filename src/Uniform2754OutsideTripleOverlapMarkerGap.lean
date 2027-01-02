import Uniform2754OutsideTripleOverlapTraffic
import Uniform2754OutsideTripleLoadBandRelease
import Uniform2754OutsideTripleOverlapPostRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
section
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n t j : ℕ} {k : Fin 3} {r : Ticket} {e : Token} {a : Bucket n} {i : Fin n}

theorem oldCenter (tok : e∈tokens) (hit : At k t r e (a i)) (le : j≤t+1)
    (center : (Event.path k (a i)).site j = (Event.path k r).site j) :
    j+10 ≤ t+e.1 := by
  by_contra! bad
  exact centerSilent ⟨j,le,by omega,center⟩ tok hit

theorem oldUsed (tok : e∈tokens) (hit : At k t r e (a i)) (le : j≤t)
    (used : Used (Event.tapes k a) (Event.path k r) j i) : j+9 ≤ t+e.1 := by
  let p := Event.path k (a i)
  let w := Event.path k r
  have u : Used (unitTape p) w j () := used
  obtain ⟨lo,hi⟩ := (mem_tokens e).mp tok
  have mark : (FrameOf.mk (Sibling w t) (!w.dir t)).marker (unitTape p) (t+1) e.1 e.2 () :=
    ⟨by omega,by unfold Geometry.size;exact_mod_cast hi,hit.2.2⟩
  by_cases arr : p.site (j+1) = w.site (j+1)
  · have h := oldCenter (j:=j+1) tok hit (by omega) arr
    omega
  have release : ∃ b, Release (unitTape p) w j () b := by
    by_cases ex : Extra (unitTape p) w j ()
    · exact ⟨true,sendRelease _ _ ex⟩
    have inc : (unitTape p).incoming (w.cursor j) () ≠ 0 := fun h => ex ⟨u,h⟩
    rw [incomingEq,if_neg u.1] at inc
    split at inc
    · rename_i visit
      refine ⟨false,normalRelease _ _ ?_⟩
      rw [w.follows] at arr
      change (unitTape p).pos () (j+1) ≠ _ at arr
      unfold Sibling
      cases d : w.dir j <;> simp only [d,Bool.not_false,Bool.not_true] at arr ⊢ <;> tauto
    contradiction
  obtain ⟨b,g⟩ := release
  have h := (Mandatory.releasedAll le g mark).1
  omega

/-- Markers strictly before the rightmost position and shallower than
depth nine cannot coincide with nearby Used appointments. -/
theorem noMiddle {d : ℕ} (tok : e∈tokens) (left : e.2 < 2^e.1)
    (depth : e.1 < 9) (hit : At k t r e (a i)) (lo : 1≤d) (hi : d≤8)
    (used : Used (Event.tapes k a) (Event.path k r) (t+1+d) i) : False := by
  obtain ⟨_,y⟩ := (mem_tokens _).mp tok
  have mark : (firstFrame k r t).marker (Event.tapes k a) (t+1) e.1 e.2 i :=
    ⟨by omega,by unfold Geometry.size;exact_mod_cast y,hit.2.2⟩
  rcases Overlap.shape lo hi depth.le mark (anchor k r t) used with ⟨age,v,_⟩|⟨age,_⟩
  · have h : (e.2:ℤ) < Geometry.size e.1 := by unfold Geometry.size;exact_mod_cast left
    rw [age] at h
    exact h.ne v
  omega

variable (D : Traffic n)

private theorem pastSlot (j : ℕ) (hj : j ∈ D.times i) (age : j+9 ≤ t) :
    j+D.toSchedule.span t i ≤ t := by
  by_cases g : t-j=9
  · have mem : i ∈ D.toSchedule.prior t 9 :=
      mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show t-9=j by omega]⟩
    rw [Schedule.span,if_pos mem]
    omega
  by_cases g' : t-j=10
  · have mem : i ∈ D.toSchedule.prior t 10 :=
      mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show t-10=j by omega]⟩
    unfold Schedule.span
    split_ifs <;> omega
  have := D.toSchedule.interval t i
  omega

theorem freeMarker (live : D.Live k r a) (tok : e∈tokens) (left : e.2 < 2^e.1)
    (depth : e.1 < 9) (hit : At k t r e (a i))
    (away : t+1 ∉ D.times i ∧ t+1 ∉ D.starts i) :
    (∀ j∈D.times i ∪ D.starts i, j+D.toSchedule.span (t+e.1) i ≤ t+e.1 ∨ t+10 ≤ j) ∧
    (∀ j∈D.centers i, j+D.toSchedule.span (t+e.1) i ≤ t+1+e.1 ∨ t+10 ≤ j) := by
  have span := (D.toSchedule.interval (t+e.1) i).2
  have usedLate (j : ℕ) (hj : t+1 < j)
      (u : Used (Event.tapes k a) (Event.path k r) j i) : t+10 ≤ j := by
    by_contra fail
    exact noMiddle (d:=j-(t+1)) tok left depth hit (by omega) (by omega)
      (by rw [show t+1+(j-(t+1))=j by omega]; exact u)
  have later (j : ℕ) (hj : j∈D.centers i) (lo : t+1 ≤ j) : t+10 ≤ j := by
    induction j,lo using Nat.le_induction with
    | base =>
      have := oldCenter tok hit le_rfl (live.center i _ hj)
      omega
    | succ j lo ih =>
      rcases D.trace i j hj with prev|start
      · exact Nat.le_succ_of_le (ih prev)
      have ne : j ≠ t+1 := by rintro rfl; exact away.2 start
      exact Nat.le_succ_of_le (usedLate j (by omega) (live.land i j start).1)
  constructor
  · intro j hj
    rcases mem_union.mp hj with vis|start
    · rcases live.visit i j vis with u|c
      · by_cases e : j ≤ t
        · have g := oldUsed tok hit e u
          exact Or.inl (D.pastSlot j vis (by omega))
        have ne : j ≠ t+1 := by rintro rfl; exact away.1 vis
        exact Or.inr (usedLate j (by omega) u)
      by_cases e : j ≤ t+1
      · have g := oldCenter tok hit e (live.center i j c)
        exact Or.inl (D.pastSlot j vis (by omega))
      exact Or.inr (later j c (by omega))
    obtain ⟨u,land⟩ := live.land i j start
    by_cases e : j ≤ t
    · have g := oldCenter (j:=j+1) tok hit (by omega) land
      exact Or.inl (by omega)
    have ne : j ≠ t+1 := by rintro rfl; exact away.2 start
    exact Or.inr (usedLate j (by omega) u)
  intro j hj
  by_cases e : j ≤ t+1
  · have g := oldCenter tok hit e (live.center i j hj)
    exact Or.inl (by omega)
  exact Or.inr (later j hj (by omega))

#print axioms freeMarker
end

open Finset Contacts Batch Window
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_add size_pos orient size_mono size_succ)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
