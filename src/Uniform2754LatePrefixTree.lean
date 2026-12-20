import Uniform2754LatePrefixBox

/-! Propagate a weighted cover of route histories through the recurrence.
Labels can branch and overlap. Conditions on each node are products of a
target event and one helper event per lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 1000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix

structure Node (n : ℕ) where
  targetEvent : Ticket → Prop
  lanes : Conditions n
  bill : Bill n
  state : State
  factor : ℚ

def Node.charge (u : Node n) := chargeOn u.bill u.targetEvent u.lanes
def Node.cap (u : Node n) (f : State → ℚ) :=
  weight u.targetEvent u.lanes * (u.factor * f u.state)

def Node.cut (u : Node n) : Bill n := fun x y =>
  if u.targetEvent x ∧ history u.lanes y then u.bill x y else 0

theorem Node.leaves (u : Node n) (f : State → ℚ)
    (h : ∀ x y, u.targetEvent x → history u.lanes y → u.bill x y ≤ u.factor * f u.state) :
    u.charge ≤ u.cap f := by
  unfold Node.charge Node.cap
  rw [←constantCharge]
  unfold chargeOn
  apply avgMono
  intro x
  apply avgMono
  intro y
  split
  · rename_i m
    exact h x y m.1 m.2
  · exact le_rfl

private theorem avg_list {A X : Type} [Fintype X] (l : List A) (f : A → X → ℚ) :
    avg (fun x => (l.map fun a => f a x).sum) = (l.map fun a => avg (f a)).sum := by
  induction l with
  | nil => simp [avg]
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons]
    unfold avg at *
    rw [sum_add_distrib,add_div,ih]

/-- A list preserves multiplicities if the same child occurs more than once. -/
theorem child_list (u : Node n) (l : List (Node n))
    (cover : ∀ x y, u.cut x y ≤ (l.map fun v => v.cut x y).sum) :
    u.charge ≤ (l.map Node.charge).sum := by
  have eq : avg (fun x => avg (fun y => (l.map fun v => v.cut x y).sum)) =
      (l.map Node.charge).sum := by
    simp_rw [avg_list]
    rfl
  rw [←eq]
  unfold Node.charge chargeOn
  apply avgMono
  exact fun x => avgMono (cover x)


def rootNode (k : Fin 3) (B : Bill n) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    Node n :=
  ⟨parentEvent k o,ownerLane k (fixedOwner k o) S,B,startState S.card,1⟩

#print axioms child_list
#print axioms Node.leaves
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
