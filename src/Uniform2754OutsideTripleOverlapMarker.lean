import Uniform2754OutsideTripleOverlapTraffic
import Uniform2754OutsideTripleLoadBandRelease
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
