import Uniform2754ChainRepairPhysicalGrades
import Uniform2754ChainRepairPhysicalReverse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
def stampVisit (s : ℕ) (d : Fin 4) (k : ℕ) : Visit :=
  if hs : s+4≤36 then ⟨s,d,min k 7,min_le_right ..,by omega⟩
  else ⟨0,0,0,by decide,by decide⟩

def readRow (r s : ℕ) (x : H) : List (Fin 4) → List (Record H) → List Visit
  | d::ds,u::us => (u.grades r x).map (stampVisit s d) ++ readRow r s x ds us
  | _,_ => []

def readAll (r : ℕ) (x : H) (m : ℕ → List (Fin 4)) : List ℕ → Atlas H → List Visit
  | b::bs,u::us => readRow r b x (m b) u ++ readAll r x m bs us
  | _,_ => []

theorem readOne {p : Menu} {ds : List (Fin 4)} {us : List (Record H)}
    (hs : s+4≤36) (m : plan p r q z s a w ds A us) (x : H) :
    cell x A + (readRow r s x ds us).length ≤ 1 ∧
    ∀ v∈readRow r s x ds us,s≤v.date ∧ v.date<s+4 ∧ v.holds (a x) w := by
  induction ds generalizing A us with
  | nil =>
    cases us <;> simp [readRow,cell] <;> split <;> omega
  | cons d ds ih =>
    cases us with
    | nil => simp [plan] at m
    | cons u us =>
      rw [plan] at m
      obtain ⟨e,g⟩ := Record.account x m.1
      obtain ⟨b,l⟩ := ih m.2
      rw [readRow]
      constructor
      · rwa [List.length_append,List.length_map,←Nat.add_assoc,e]
      intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
        obtain ⟨small,paid⟩ := g k hk
        simp only [stampVisit,dif_pos hs,Visit.date,Visit.holds,min_eq_left small]
        exact ⟨by omega,by omega,paid⟩
      exact l v hv

variable {R : Ranks H}
theorem itinerary [Fintype H] {bs : List ℕ} {us : Atlas H} {p : Choose H}
    (hs : ∀ b∈bs,b+4≤36)
    (sort : bs.Pairwise (fun i j => i+4≤j))
    (m : possible p r q z a w R bs us) (x : H) :
    let vs := readAll r x (missing a w R) bs us
    vs.Pairwise (fun y z => y.date < z.date) ∧
      ∀ v∈vs,(∃ b∈bs,b≤v.date ∧ v.date<b+4) ∧ v.holds (a x) w := by
  dsimp only
  induction bs generalizing us with
  | nil => cases us <;> simp [readAll]
  | cons b bs ih =>
    cases us with
    | nil => simp [possible] at m
    | cons u us =>
      obtain ⟨ord,st⟩ := List.pairwise_cons.mp sort
      rw [possible] at m
      obtain ⟨sm,l⟩ := readOne (hs b List.mem_cons_self) m.1 x
      obtain ⟨prev,y⟩ := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi)) st m.2
      rw [readAll,List.pairwise_append]
      constructor
      · refine ⟨?_,prev,?_⟩
        · have c := Nat.le_of_add_left_le sm
          generalize readRow r b x (missing a w R b) u = ds at c ⊢
          cases ds with
          | nil => simp
          | cons t ts =>
            cases ts with
            | nil => simp
            | cons => simp at c
        intro i hi j hj
        obtain ⟨⟨k,hk,lo,_⟩,_⟩ := y j hj
        exact lt_of_lt_of_le (l i hi).2.1 ((ord k hk).trans lo)
      intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · obtain ⟨lo,hi,t⟩ := l v hv
        exact ⟨⟨b,List.mem_cons_self,lo,hi⟩,t⟩
      obtain ⟨⟨k,hk,c⟩,t⟩ := y v hv
      exact ⟨⟨k,List.mem_cons_of_mem _ hk,c⟩,t⟩

#print axioms itinerary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
