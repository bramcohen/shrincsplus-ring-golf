import Uniform2754IncompleteD1TurnSum
import Uniform2754LatePrefixPhysicalMode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n t j : ℕ} {k : Fin 3} {P : Ticket → Prop} {H : Conditions n}
variable {K : Finset (Fin n)} {x : Ticket} {y : Fin n → Ticket} {tr : Trace n j}

def realized (K : Finset (Fin n)) (p : Option (WaitingPair n)) (x : Ticket)
    (y : Fin n → Ticket) (t : ℕ) : TurnCase n :=
  let S := K.filter fun i => Event.turn (y i) t = Event.turn x t
  match p with
  | none => ⟨S,Event.turn x t,false,false⟩
  | some w => ⟨S,Event.turn x t,Event.turn (y w.inner) t,Event.turn (y w.outer) t⟩

theorem realized_mem (K : Finset (Fin n)) (p : Option (WaitingPair n)) (x : Ticket)
    (y : Fin n → Ticket) (t : ℕ) : realized K p x y t ∈ branches K p := by
  let S := K.filter fun i => Event.turn (y i) t = Event.turn x t
  refine List.mem_flatMap.mpr ⟨S,Finset.mem_toList.mpr (mem_powerset.mpr (filter_subset _ _)),?_⟩
  have bits (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  refine List.mem_flatMap.mpr ⟨Event.turn x t,bits _,?_⟩
  cases p with
  | none => exact List.mem_singleton.mpr rfl
  | some w =>
    exact List.mem_flatMap.mpr ⟨Event.turn (y w.inner) t,bits _,
      List.mem_map.mpr ⟨Event.turn (y w.outer) t,bits _,rfl⟩⟩

theorem realized_hit {p : Option (WaitingPair n)} (pair : readyPair k t H K p)
    (px : P x) (hy : history H y) :
    let z := realized K p x y t
    parentTurn P t z.parent x ∧ history (z.lanes p H K t) y := by
  let S := K.filter fun i => Event.turn (y i) t = Event.turn x t
  have keep : history (thinLanes H K S t (Event.turn x t)) y := by
    intro i
    refine ⟨hy i,fun hi => ?_⟩
    simp only [thinBits,S,mem_filter,hi,true_and]
    cases Event.turn (y i) t <;> cases Event.turn x t <;> decide
  cases p with
  | none => exact ⟨⟨px,rfl⟩,keep⟩
  | some w => exact ⟨⟨px,rfl⟩,pairCovers (t:=t) (pair w rfl).1 keep⟩

theorem realized_kept (p : Option (WaitingPair n)) :
    (realized (active k x y tr t) p x y t).kept = survivors k x y tr t := by
  cases p <;> rfl

theorem realized_mode (l : Bool → Fin n) (h : atTime tr t = some (.inr l)) :
    let b := Event.turn x t
    let p := some (WaitingPair.mk (l b) (l (!b)) b)
    (realized K p x y (t+1)).mode p = modeOf x y tr (t+1) := by
  rw [modeOf,h]
  rfl

#print axioms realized_mem
#print axioms realized_hit
#print axioms realized_mode
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
