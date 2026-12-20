import Uniform2754IncompleteTerminalActiveSets
import Uniform2754IncompleteTerminalStatus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {x y : Fin n → Choice}

def modelsAt (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n))
    (w : ℕ) (x : Fin n → Choice) :=
  ∀ i ∈ s, Models (Event.path k (b i)) (Event.path k r) w (x i).1

theorem priorEq (a : modelsAt k r b s 36 x) (d : modelsAt k r b s 40 y) :
    prior s y false = liveSet (active s x) x := by
  ext i
  simp only [prior,liveSet,active,mem_filter,true_and]
  constructor
  · rintro ⟨m,t⟩
    have l := (handoff (a i m) (d i m)).trans t
    refine ⟨⟨m,?_⟩,l⟩
    intro e
    rw [e] at l
    contradiction
  rintro ⟨⟨m,_⟩,l⟩
  exact ⟨m,(handoff (a i m) (d i m)).symm.trans l⟩

theorem runCase {v : Run} (h : v ≠ .dark) :
    starts v = true ∨ ∃ j, slotOf v = some j := by
  cases v <;> simp_all [starts,slotOf]

theorem addedDisjoint (a : modelsAt k r b s 36 x) (d : modelsAt k r b s 40 y) :
    Disjoint (active s x) (added s y false) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨m,l⟩ := mem_filter.mp hi
  obtain ⟨z,no⟩ := mem_sdiff.mp hj
  rcases runCase (mem_filter.mp z).2 with init | ⟨j,eq⟩
  · exact no (mem_filter.mpr ⟨m,rfl,init⟩)
  rcases runCase l with init | ⟨t,et⟩
  · rw [priorCenter (a i m) (d i m) init] at eq
    contradiction
  exact oneSlot (a i m) (d i m) et eq

theorem activeUnion (a : modelsAt k r b s 36 x) (d : modelsAt k r b s 40 y) :
    active s x ∪ added s y false = active s x ∪ active s y := by
  have sub : prior s y false ⊆ active s x := by
    rw [priorEq a d]
    exact filter_subset _ _
  ext i
  simp only [added,mem_union,mem_sdiff]
  have l : i ∈ prior s y false → i ∈ active s x := fun h => sub h
  tauto

#print axioms priorEq
#print axioms addedDisjoint
#print axioms activeUnion
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
