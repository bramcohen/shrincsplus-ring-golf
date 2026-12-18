import Uniform2754ChainRepairPhysicalBlock
import Uniform2754ChainRepairPhysicalRepeat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
def cell (x : H) (A : Finset H) : ℕ := if x∈A then 1 else 0
def sortedGrades (x : H) : ℕ → ℕ → List (Finset H) → List ℕ
  | _,_,[] => []
  | j,r,U::ys => (if x∈U then [j] else []) ++ sortedGrades x (step j r U.card) (r-U.card) ys

def packetGrades (x : H) : Packet H → List ℕ
  | [] => []
  | (i,k)::xs => (if x=i then [k] else []) ++ packetGrades x xs

def Record.grades (r : ℕ) (x : H) : Record H → List ℕ
  | .direct i => if x=i then [0] else []
  | .ordered ys _ _ _ _ xs => sortedGrades x 1 r ys ++ packetGrades x xs

def validGrades (s : ℕ) (d : Fin 4) (a w : Contacts.Path) (j : List ℕ) :=
  ∀ k∈j,k≤7 ∧ kept s d k a w

variable {p : Policy} {D : Finset H} {l b h : ℕ} {ys : List (Finset H)}

theorem sorted (x : H) (m : Trail q s d p a w j r g A ys b h l D) :
    cell x A+(sortedGrades x j r ys).length=cell x D ∧
    validGrades s d (a x) w (sortedGrades x j r ys) := by
  induction m with
  | done => simp [sortedGrades,validGrades]
  | @take j r g A U ys b e l D ok zero dis size early real tail ih =>
    rw [sortedGrades]
    by_cases t : x∈U
    · have z := disjoint_right.mp dis t
      have k := ih.1
      simp [cell,z,t] at k
      rw [if_pos t]
      constructor
      · simpa [cell,z,add_comm] using k
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · have pos : 0 < g := Nat.pos_of_ne_zero (by intro z;simp [stop,z] at zero)
        have ul := (ok pos).1
        have cap : cut s d≤8 := by unfold cut;split <;> omega
        exact ⟨by omega,real x t⟩
      exact ih.2 _ hy
    simpa [cell,t] using ih

theorem packedGrades (x : H) {xs : Packet H}
    (m : legalPacket s d j a w l g A xs) :
    cell x A+(packetGrades x xs).length=cell x (grow A xs) ∧
    validGrades s d (a x) w (packetGrades x xs) := by
  induction xs generalizing l g A with
  | nil => simp [grow,packetGrades,validGrades]
  | cons y ys ih =>
    obtain ⟨i,k⟩ := y
    cases l with
    | zero => simp [legalPacket] at m
    | succ l =>
      rw [legalPacket] at m
      obtain ⟨_,na,_,sm,ke,rest⟩ := m
      have claim := ih rest
      rw [grow,packetGrades]
      by_cases t : x=i
      · subst i
        rw [if_pos rfl]
        constructor
        · simpa [cell,na,add_comm] using claim.1
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · have cap : cut s d≤8 := by unfold cut;split <;> omega
          exact ⟨by omega,ke⟩
        exact claim.2 _ hy
      simpa [cell,t] using claim

theorem Record.account (x : H) {u : Record H} (m : u.valid p r q s d a w A g) :
    cell x A+(u.grades r x).length=cell x (u.output A) ∧
    validGrades s d (a x) w (u.grades r x) := by
  cases u with
  | direct i =>
    rw [Record.valid] at m
    by_cases t : x=i
    · subst i
      simp [grades,output,cell,m.2.1,validGrades,kept,m.2.2]
    simp [grades,output,cell,t,validGrades]
  | ordered ys b h l D xs =>
    rw [Record.valid] at m
    obtain ⟨e,z⟩ := sorted x m.1
    obtain ⟨f,y⟩ := packedGrades x m.2
    rw [grades,output,List.length_append,←Nat.add_assoc,e,f]
    exact ⟨rfl,fun k hk => (List.mem_append.mp hk).elim (z k) (y k)⟩

#print axioms Record.account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
