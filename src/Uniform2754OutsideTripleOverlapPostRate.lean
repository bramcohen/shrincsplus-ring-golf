import Uniform2754OutsideTripleOverlapPost
import Uniform2754OutsideTripleOwnerTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
section
variable {n t b s u : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {i : Fin n}

private theorem short (hb : b ≤ 1) (lo : 8 ≤ u) (hi : u ≤ 11)
    (eq : t+1=s+u) (endp : t+10+b ≤ 44) (nn : ∀ a,0 ≤ W a)
    (ok : ∀ a x y, Bridge.fixed k s (u+(9+b)) x y → W (update a i x) = W (update a i y)) :
    Repair.Local k t r W i (0,b) (1/((2:ℚ)^(u+b-2)-1)) := by
  by_cases e : 9 ≤ u
  · exact Bridge.shortLocal hb e hi eq endp nn ok
  obtain rfl : u=8 := by omega
  have rate : (↑(ceiling (2^8) * ceiling (2^(9+b))) : ℚ) / ↑(2^(8+(9+b))/2049 : ℕ) =
      1/((2:ℚ)^(8+b-2)-1) := by interval_cases b <;> norm_num [ceiling]
  intro a
  rw [←rate]
  refine Bridge.price (s:=s) (k:=k) (by omega) (by omega) _ ?_ _ (fun _ => nn _) (ok a)
  intro x y hx hy
  rw [←eq]
  exact FrameOf.siteUnique hx.2.2 hy.2.2

private theorem stable {L : List (Mark n)} {x y : Ticket} (a : Bucket n)
    (cols : (draw k x).2 = (draw k y).2)
    (last : (Event.path k x).site 44 = (Event.path k y).site 44)
    (pos : ∀ m∈L,m.i=i →
      (Event.path k x).site (m.u+1+m.c) = (Event.path k y).site (m.u+1+m.c)) :
    cost k r L (update a i x) = cost k r L (update a i y) := by
  have eq : tag k x = tag k y := Prod.ext last (congrArg (fun z => z.2.1) cols)
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext l
    by_cases e : l=i
    · subst l; simp only [comp_apply,update_self,eq]
    simp only [comp_apply,update_of_ne e]
  unfold cost
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr_right fun hm => ?_)
  by_cases e : m.i = i
  · simp only [e,update_self,At,pos m hm e]
  simp only [update_of_ne e]

variable (D : Traffic n)

theorem bridgeLocal {L : List (Mark n)}
    (supported : D.Supported k r W) (hb : b≤1) (ht : t≤33)
    (lo : 8≤u) (hi : u≤D.toSchedule.span t i)
    (away : t+1 ∉ D.times i ∧ t+1 ∉ D.starts i)
    (ok : ∀ m∈L, m.i=i → ∀ x : Ticket, At k m.u r (m.c,m.y) x → At k t r (0,b) x →
      m.u+m.c+u ≤ t ∨ (t+10+b ≤ m.u+1+m.c ∧ m.u+1+m.c ≤ 44)) :
    Repair.Local k t r (fun a => W a * cost k r L a) i (0,b) (1/((2:ℚ)^(u+b-2)-1)) := by
  let F := fun a => W a * cost k r L a
  have nn (a) : 0 ≤ F a := mul_nonneg (supported.nn a) (indNN _)
  have cap := hi.trans (D.toSchedule.interval t i).2
  by_cases hit : ∃ a, F a ≠ 0 ∧ At k t r (0,b) (a i)
  · obtain ⟨a,h,at0⟩ := hit
    obtain ⟨w,g⟩ := mul_ne_zero_iff.mp h
    obtain ⟨live,cen⟩ := D.clear (supported.seen a w) hb at0 away
    have lim (j) (hj : j ∈ D.times i ∪ D.starts i) : j<44 := by
      rcases mem_union.mp hj with l|l
      · exact D.limit i j l
      exact D.startsLt i j l
    have z : holds k r L a := by
      by_contra no
      simp [cost,Masks.ind,no] at g
    have sep (m) (hm : m ∈ L) (e : m.i = i) :
        m.u+m.c+u ≤ t ∨ (t+10+b ≤ m.u+1+m.c ∧ m.u+1+m.c ≤ 44) := by
      have p := z m hm
      rw [e] at p
      exact ok m hm e _ p at0
    by_cases start : u ≤ t+1
    · let s := t+1-u
      have eq : t+1=s+u := by unfold s;omega
      refine short hb lo cap eq (by omega) nn ?_
      intro d x y fix
      have last := Bridge.later fix 44 (by omega) le_rfl
      refine congrArg₂ (· * ·) (supported.stable d i x y fix.1.2.1 last ?_ ?_)
        (stable d fix.1.2.1 last ?_)
      · intro j hj
        exact Bridge.bridgeVisit fix (by omega) j (lim j hj) (by have := live j hj;omega)
      · intro j hj
        rcases cen j hj with before|after
        · exact Bridge.earlier fix (by omega) j (by omega)
        exact Bridge.later fix j (by omega) (D.centersLe i j hj)
      intro m hm e
      rcases sep m hm e with before|after
      · exact Bridge.earlier fix (by omega) _ (by omega)
      exact Bridge.later fix _ (by omega) after.2
    have rate : 1/(511+512*(b:ℚ)) ≤ 1/((2:ℚ)^(u+b-2)-1) := by
      interval_cases u <;> interval_cases b <;> norm_num
    have small : Repair.Local k t r F i (0,b) (1/(511+512*(b:ℚ))) := by
      refine freshLocal nn hb (by omega) i ?_
      intro _ _ _ d x y fix
      have last := Owner.later fix 44 (by omega) le_rfl
      refine congrArg₂ (· * ·) (supported.stable d i x y fix.1 last ?_ ?_)
        (stable d fix.1 last ?_)
      · intro j hj
        exact Bridge.ownerVisit fix j (lim j hj) (by have := live j hj;omega)
      · intro j hj
        exact Owner.later fix j (by have := cen j hj;omega) (D.centersLe i j hj)
      intro m hm e
      have := sep m hm e
      exact Owner.later fix _ (by omega) (by omega)
    exact fun d => (small d).trans (mul_le_mul_of_nonneg_right rate (sum_nonneg fun x _ => nn _))
  intro a
  have pos : 0 ≤ 1/((2:ℚ)^(u+b-2)-1) := by
    interval_cases u <;> interval_cases b <;> norm_num
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg pos (sum_nonneg fun x _ => nn _))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      hit ⟨update a i x,nz,by simpa only [update_self] using hx⟩ : F (update a i x) = 0).le
  exact le_rfl

#print axioms bridgeLocal
end

variable {n t b j : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (D : Traffic n)

/-- Old labels requiring a reduced preceding interval. At distance nine,
only coordinate zero can reappear. -/
def oldPins (j t : ℕ) (L : List (Mark n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ m∈L, m.u=j ∧ m.i=i ∧ (t=j+9 → m.y=0)

def postSpan (j t : ℕ) (L : List (Mark n)) (i : Fin n) :=
  if i ∈ oldPins j t L ∧ j+9 ≤ t then min (D.toSchedule.span t i) (t-j-1)
  else D.toSchedule.span t i

theorem postLocal {L : List (Mark n)}
    (supported : D.Supported k r W) (hb : b≤1) (ht : t≤33)
    (prior : j<t) (ne : t≠j+1 ∨ b=1)
    (ok : ∀ m∈L, m.y ≤ 2^m.c ∧ (m.u=j ∧ m.c≤1 ∨ t < m.u ∧ m.u+m.c ≤ 43))
    (i : Fin n) (away : t+1 ∉ D.times i ∧ t+1 ∉ D.starts i) :
    Repair.Local k t r (fun a => W a * cost k r L a) i (0,b)
      (1/((2:ℚ)^(D.postSpan j t L i+b-2)-1)) := by
  obtain ⟨lo,hi⟩ := D.toSchedule.interval t i
  refine D.bridgeLocal supported hb ht ?_ ?_ away ?_
  · unfold postSpan; split <;> omega
  · unfold postSpan; split <;> omega
  intro m hm e x pin at0
  obtain ⟨y,⟨u,c⟩|⟨future,lim⟩⟩ := ok m hm
  · rw [u] at pin ⊢
    rcases postPin prior c hb y pin at0 with near|⟨nine,zero⟩|late
    · omega
    · have olds : i ∈ oldPins j t L := mem_filter.mpr ⟨mem_univ _,m,hm,u,e,fun _ => zero⟩
      rw [postSpan,if_pos ⟨olds,by omega⟩]
      left;omega
    have olds : i ∈ oldPins j t L :=
      mem_filter.mpr ⟨mem_univ _,m,hm,u,e,fun _ => by omega⟩
    rw [postSpan,if_pos ⟨olds,by omega⟩]
    left;omega
  have gap := lt_of_not_ge fun bad => pairWide future bad hb y at0 pin
  omega

#print axioms postLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
