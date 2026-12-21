import Uniform2754IncompleteSideLive
import Uniform2754IncompleteSideTally
import Uniform2754IncompleteSideSubsum
namespace Uniform2754.SideEval.Wide

def contribution (w i stride r a hi : Nat) (u : Nat × Items) :=
  if a ≤ start u.1 then digit w i (lookup hi u.2 <<< ((u.1-r)*stride)) else 0

theorem collectedTotal (w i stride r lo a hi : Nat) (xs : Live)
    (order : Ordered start xs) (le : lo ≤ a) :
    tally a (atDigit w i (collect stride r lo hi xs)) =
      total (contribution w i stride r a hi) xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨b,z⟩ := e
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp order
    rw [collect,bleIf]
    split
    · simp only [atDigit,List.map_cons,tally,total,List.sum_cons,contribution] at ih ⊢
      rw [ih tail]
      rfl
    rename_i lt
    have zero : ∀ u ∈ (b,z)::xs, contribution w i stride r a hi u = 0 := by
      intro u hu
      have h : start u.1 ≤ start b := by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Nat.le_refl _
        exact all u hu
      rw [contribution,if_neg (by omega)]
    have eq : (((b,z)::xs).map (contribution w i stride r a hi)) =
        ((b,z)::xs).map (fun _ => 0) := List.map_congr_left zero
    rw [total,eq]
    have zsum (ys : Live) : (ys.map fun _ => (0:Nat)).sum = 0 := by
      induction ys with
      | nil => rfl
      | cons _ _ h => simp [h]
    rw [zsum]
    rfl

theorem collectedLength (stride r lo hi : Nat) (xs : Live) :
    (collect stride r lo hi xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons u xs ih =>
    obtain ⟨b,z⟩ := u
    rw [collect,bleIf]
    split <;> simp [ih]

theorem collectedLimit (w B t r lo hi : Nat) (xs : Live) (pos : 0 < B)
    (h : ∀ u ∈ xs, lo ≤ start u.1 → Below w B (lookup hi u.2)) :
    Limited w B (collect (t*w) r lo hi xs) := by
  induction xs with
  | nil => simp [Limited,collect]
  | cons u xs ih =>
    obtain ⟨b,z⟩ := u
    rw [collect,bleIf]
    split
    · rename_i le
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · change Below w B (lookup hi z <<< ((b-r)*(t*w)))
        rw [←Nat.mul_assoc]
        exact (h (b,z) (by simp) le).shift pos _
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) e he
    simp [Limited]

#print axioms collectedTotal
#print axioms collectedLimit
end Uniform2754.SideEval.Wide
