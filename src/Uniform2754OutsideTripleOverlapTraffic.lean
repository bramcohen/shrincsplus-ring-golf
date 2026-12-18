import Uniform2754OutsideTripleOwnerSchedule
import Uniform2754OutsideTripleOverlapSame
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Contacts Batch Function Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

structure Traffic (n : ℕ) extends Schedule n where
  starts : Fin n → Finset ℕ
  centers : Fin n → Finset ℕ
  startsLt : ∀ i, ∀ j∈starts i,j<44
  centersLe : ∀ i, ∀ j∈centers i,j≤44
  trace : ∀ i j, j+1∈centers i → j∈centers i ∨ j∈starts i

namespace Traffic
variable {n : ℕ} (D : Traffic n)
structure Live (k : Fin 3) (r : Ticket) (a : Bucket n) : Prop where
  visit : ∀ i, ∀ j∈D.times i, Used (Event.tapes k a) (Event.path k r) j i ∨ j ∈ D.centers i
  land : ∀ i, ∀ j∈D.starts i, Used (Event.tapes k a) (Event.path k r) j i ∧
    (Event.path k (a i)).site (j+1) = (Event.path k r).site (j+1)
  center : ∀ i, ∀ j∈D.centers i,(Event.path k (a i)).site j = (Event.path k r).site j

variable {k : Fin 3} {r : Ticket} {a : Bucket n} {t b : ℕ} {i : Fin n}

private theorem old (j : ℕ) (hj : j ∈ D.times i) (age : j+9 ≤ t) :
    j+D.toSchedule.span t i ≤ t := by
  by_cases e : t-j=9
  · have mem : i ∈ D.toSchedule.prior t 9 :=
      mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show t-9=j by omega]⟩
    rw [Schedule.span,if_pos mem]
    omega
  by_cases e' : t-j=10
  · have mem : i ∈ D.toSchedule.prior t 10 :=
      mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show t-10=j by omega]⟩
    unfold Schedule.span
    split_ifs <;> omega
  have := D.toSchedule.interval t i
  omega

theorem clear (live : D.Live k r a) (hb : b≤1) (hit : At k t r (0,b) (a i))
    (away : t+1 ∉ D.times i ∧ t+1 ∉ D.starts i) :
    (∀ j∈D.times i ∪ D.starts i, j+D.toSchedule.span t i ≤ t ∨ t+10+b ≤ j) ∧
    (∀ j∈D.centers i, j+D.toSchedule.span t i ≤ t+1 ∨ t+10+b ≤ j) := by
  have span := (D.toSchedule.interval t i).2
  have usedLate (j : ℕ) (hj : t+1 < j)
      (u : Used (Event.tapes k a) (Event.path k r) j i) : t+10+b ≤ j := by
    by_contra fail
    exact noNearby (d:=j-(t+1)) hb (by omega) (by omega) hit
      (by rw [show t+1+(j-(t+1))=j by omega]; exact u)
  have later (j : ℕ) (hj : j∈D.centers i) (lo : t+1 ≤ j) : t+10+b ≤ j := by
    induction j,lo using Nat.le_induction with
    | base =>
      have := centerEarlier hb le_rfl hit (live.center i _ hj)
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
        · have g := (Repair.earlier (u:=t-j) hb (by omega) hit u).1
          exact Or.inl (D.old j vis (by omega))
        have ne : j ≠ t+1 := by rintro rfl; exact away.1 vis
        exact Or.inr (usedLate j (by omega) u)
      by_cases e : j ≤ t+1
      · have g := centerEarlier hb e hit (live.center i j c)
        exact Or.inl (D.old j vis (by omega))
      exact Or.inr (later j c (by omega))
    obtain ⟨u,land⟩ := live.land i j start
    by_cases e : j ≤ t
    · have g := centerEarlier (j:=j+1) hb (by omega) hit land
      exact Or.inl (by omega)
    have ne : j ≠ t+1 := by rintro rfl; exact away.2 start
    exact Or.inr (usedLate j (by omega) u)
  intro j hj
  by_cases e : j ≤ t+1
  · have g := centerEarlier hb e hit (live.center i j hj)
    exact Or.inl (by omega)
  exact Or.inr (later j hj (by omega))

theorem same (live : D.Live k r a) (hb : b≤1) (hit : At k t r (0,b) (a i))
    (occ : t+1 ∈ D.times i ∨ t+1 ∈ D.starts i) : b=1 := by
  apply noSame hb hit
  rcases occ with vis|start
  · rcases live.visit i _ vis with u|c
    · exact u
    have := centerEarlier hb le_rfl hit (live.center i _ c)
    omega
  exact (live.land i _ start).1

#print axioms clear
#print axioms same
end Traffic
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
