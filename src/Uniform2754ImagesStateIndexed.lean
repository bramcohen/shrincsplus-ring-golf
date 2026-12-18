import Uniform2754ImagesStateMachine
namespace Uniform2754.Calls.Stream
variable {V : Type} {n : ℕ}

def tabulate (f : Fin n → V) : Machine V :=
  ⟨ℕ,0,fun i => if h : i < n then some (f ⟨i,h⟩,i+1) else none⟩
theorem tabulated (f : Fin n → V) : realizes (tabulate f) ((List.finRange n).map f) := by
  refine ⟨⟨fun s i => s = i,?_⟩,rfl⟩
  intro s i v h e
  change ℕ at s
  change s = i at h
  subst s
  obtain ⟨b,q⟩ := List.getElem?_eq_some_iff.mp e
  have z : i < n := by simpa using b
  simp only [List.getElem_map,List.getElem_finRange] at q
  exact ⟨i+1,by simp [tabulate,z]; exact q,rfl⟩
#print axioms tabulated
end Uniform2754.Calls.Stream
