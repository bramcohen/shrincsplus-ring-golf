import Uniform2754ChainRepairPhysicalStored
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
structure Visit where
  block : ℕ
  slot : Fin 4
  grade : ℕ
  small : grade ≤ 7
  early : block+slot.val<36

namespace Visit
def date (u : Visit) := u.block+u.slot.val
def holds (u : Visit) (a w : Contacts.Path) :=
  kept u.block u.slot u.grade a w
def fee (u : Visit) (M : ℚ) (b : Bool) := tariff u.date u.grade M b

def reached (a w : Contacts.Path) (xs : List Visit) :=
  ∀ u∈xs,u.holds a w

def nextCost (u v : Visit) (M : ℚ) :=
  if u.date+12≤v.date+v.grade then u.fee M true / 3 else u.fee M true

def tailCost (u : Visit) (M : ℚ) : List Visit → ℚ
  | [] => u.fee M false
  | v::vs => tailCost v (nextCost u v M) vs

theorem follow {u v : Visit} {M : ℚ}
    (e : Stored a w A u.date u.grade M) (o : u.date < v.date)
    (m : ∀ x∈A,v.holds (a x) w) :
    Stored a w A v.date v.grade (nextCost u v M) := by
  unfold nextCost
  split
  · exact e.third (by assumption) v.early v.small (Subset.refl _) m
  exact e.follow o v.early v.small (Subset.refl _) m

theorem tail {u : Visit} {M : ℚ} {xs : List Visit}
    (e : Stored a w A u.date u.grade M)
    (o : (u::xs).Pairwise (fun y z => y.date < z.date))
    (m : ∀ x∈A,reached (a x) w xs) :
    (A.card:ℚ) ≤ tailCost u M xs := by
  induction xs generalizing u M with
  | nil => exact e.endCost
  | cons v vs ih =>
    obtain ⟨ord,h⟩ := List.pairwise_cons.mp o
    exact ih (follow (v:=v) e (ord v List.mem_cons_self) (fun x hx => m x hx v List.mem_cons_self))
      h (fun x hx y hy => m x hx y (List.mem_cons_of_mem _ hy))

end Visit
#print axioms Visit.tail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
