import Uniform2754ChainRepairPhysicalStamps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}

variable {p : Policy} {l b h : ℕ} {D : Finset H}

theorem routeCell (i : H) {ys : List (Finset H)}
    (ok : route q s d p j r g A ys b h l D) :
    cell i A + (sortedGrades i j r ys).length = cell i D := by
  induction ys generalizing A j r g with
  | nil =>
    obtain ⟨_,_,_,_,rfl⟩ := ok
    rfl
  | cons U ys ih =>
    obtain ⟨_,_,dis,_,_,tail⟩ := ok
    have e := ih tail
    by_cases t : i∈U
    · have na := disjoint_right.mp dis t
      simpa [cell,sortedGrades,t,na,add_comm] using e
    simpa [cell,sortedGrades,t] using e

theorem bagCell (i : H) {xs : Packet H} (ok : bag s d j l g A xs) :
    cell i A + (packetGrades i xs).length = cell i (grow A xs) := by
  induction xs generalizing A g l with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨a,k⟩ := u
    cases l with
    | zero => exact False.elim ok
    | succ l =>
      obtain ⟨_,dis,_,_,tail⟩ := ok
      have e := ih tail
      rw [grow,←e]
      by_cases t : i=a
      · subst i
        simp [cell,packetGrades,dis,add_comm]
      simp [cell,packetGrades,t]

theorem fitsCell (i : H) {u : Record H} (ok : u.fits p r q s d A g) :
    cell i A + (u.grades r i).length = cell i (u.output A) := by
  cases u with
  | direct a =>
    by_cases t : i=a
    · subst i
      simp [cell,Record.grades,Record.output,ok.2]
    simp [cell,Record.grades,Record.output,t]
  | ordered =>
    rw [Record.grades,List.length_append,←Nat.add_assoc,routeCell i ok.1]
    exact bagCell i ok.2

theorem stampSafe {P : Menu} {ds : List (Fin 4)} {us : List (Record H)}
    (ok : schema P r q z s ds A us) (i : H) :
    cell i A + (stamped i (stamps s r ds us)).length ≤ 1 := by
  rw [stamped_eq]
  induction ds generalizing A us with
  | nil => simp [readRow,cell];split <;> omega
  | cons d ds ih =>
    cases us with
    | nil => exact False.elim ok
    | cons u us =>
      rw [readRow,List.length_append,List.length_map,←Nat.add_assoc,fitsCell i ok.1]
      exact ih ok.2
#print axioms stampSafe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
