import Uniform2754IncompleteD1TurnPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n t : ℕ} {k : Fin 3} {P : Ticket → Prop} {H : Conditions n}
variable {K : Finset (Fin n)}

def branches (K : Finset (Fin n)) (p : Option (WaitingPair n)) :=
  K.powerset.toList.flatMap fun S => turnList S p

def branchCost (p : Option (WaitingPair n)) (P : Ticket → Prop) (H : Conditions n)
    (K : Finset (Fin n)) (price : Price) (r : Row) (t : ℕ) (f : State → ℚ)
    (s : State) (mask : Fin n → ℕ) (l : List (Fin n)) (z : TurnCase n) :=
  z.cost p P H K price r t f s (partitionMarks mask (z.kept ∩ l.toFinset) l)
    (z.kept \ l.toFinset).card

theorem kept_eq {S : Finset (Fin n)} {p : Option (WaitingPair n)} {z : TurnCase n}
    (hz : z ∈ turnList S p) : z.kept = S := by
  obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hz
  split at hc
  · obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hc
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hd
    rfl
  · obtain rfl := List.mem_singleton.mp hc
    rfl

theorem branchSum (hi : t < 46) (ready : ∀ b ∈ K, Exposed k t (H b))
    (parent : Exposed k t P) (p : Option (WaitingPair n)) (pair : readyPair k t H K p)
    (price : Price) (r : Row) (f : State → ℚ) (source s : State)
    (eq : source.reset r t = s) (status : s.pending = p.isSome)
    (l : List (Fin n)) (hl : l.Nodup) (sub : l.toFinset ⊆ K)
    (mask : Fin n → ℕ) (marks : s.marks.active = l.map mask) (size : s.center = K.card) :
    ((branches K p).map (branchCost p P H K price r t f s mask l)).sum =
      weight P H * step price r t f source := by
  rw [branches,sum_bind,Finset.sum_map_toList,weight,mul_assoc,
    ←physical_step price r f source s eq H K hi ready false l hl sub mask marks size,mul_sum]
  apply sum_congr rfl
  intro S hS
  let m := partitionMarks mask (S ∩ l.toFinset) l
  let a := (S \ l.toFinset).card
  rw [←mul_assoc]
  refine Eq.trans ?_ (turnListCost hi ready parent p pair price r f s m a status S)
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  unfold branchCost
  rw [kept_eq hz]

#print axioms branchSum
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
