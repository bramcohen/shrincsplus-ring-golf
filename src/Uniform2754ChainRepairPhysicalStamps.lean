import Uniform2754ChainRepairPhysicalSchema
import Uniform2754ChainRepairPhysicalItinerary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}

abbrev Stamps (H : Type) := List (Visit × Finset H)
def stamped (i : H) : Stamps H → List Visit
  | [] => []
  | (v,U)::xs => (if i∈U then [v] else []) ++ stamped i xs

def sortedStamps (s : ℕ) (d : Fin 4) : ℕ → ℕ → List (Finset H) → Stamps H
  | _,_,[] => []
  | j,r,U::ys =>
      (stampVisit s d j,U)::sortedStamps s d (step j r U.card) (r-U.card) ys

def packetStamps (s : ℕ) (d : Fin 4) : Packet H → Stamps H
  | [] => []
  | (i,k)::xs => (stampVisit s d k,{i})::packetStamps s d xs

def Record.stamps (s r : ℕ) (d : Fin 4) : Record H → Stamps H
  | .direct i => [(stampVisit s d 0,{i})]
  | .ordered ys _ _ _ _ xs => sortedStamps s d 1 r ys ++ packetStamps s d xs

def stamps (s r : ℕ) : List (Fin 4) → List (Record H) → Stamps H
  | d::ds,y::ys => y.stamps s r d ++ stamps s r ds ys
  | _,_ => []

theorem stamped_append (i : H) (xs ys : Stamps H) :
    stamped i (xs ++ ys) = stamped i xs ++ stamped i ys := by
  induction xs with
  | nil => simp [stamped]
  | cons x xs ih => cases x; simp [stamped,ih]

theorem sorted_eq (i : H) (ys : List (Finset H)) :
    stamped i (sortedStamps s d j r ys) = (sortedGrades i j r ys).map (stampVisit s d) := by
  induction ys generalizing j r with
  | nil => rfl
  | cons U ys ih =>
    by_cases e : i∈U <;> simp [stamped,sortedStamps,sortedGrades,e,ih]

theorem packet_eq (i : H) (ys : Packet H) :
    stamped i (packetStamps s d ys) = (packetGrades i ys).map (stampVisit s d) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨a,b⟩ := y
    by_cases e : i=a
    · subst a; simp [stamped,packetStamps,packetGrades,ih]
    simp [stamped,packetStamps,packetGrades,e,ih]

theorem stamped_eq (i : H) (ds : List (Fin 4)) (us : List (Record H)) :
    stamped i (stamps s r ds us) = readRow r s i ds us := by
  induction ds generalizing us with
  | nil => rfl
  | cons d ds ih =>
    cases us with
    | nil => rfl
    | cons u us =>
      rw [stamps,stamped_append,ih,readRow]
      cases u with
      | direct a => by_cases e : i=a <;> simp [Record.stamps,stamped,Record.grades,e]
      | ordered => rw [Record.stamps,stamped_append,sorted_eq,packet_eq,Record.grades,List.map_append]
#print axioms stamped_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
