import Uniform2752InteriorBandRollingFlag

/-! Arrival prices inspect no donor in the previous block.
Guard prices inspect no donor in either of the last two blocks.
Thus the unused low bits can be set to one as in the rate table. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def arrivalFlag (f : Nat) := 2*(f/2) + 1
def guardFlag (f : Nat) := 4*(f/4) + 3

theorem arrival_mem {f : Nat} (hf : f < 8) : arrivalFlag f ∈ [1,3,5,7] := by
  simp [arrivalFlag]
  omega

theorem guard_mem {f : Nat} (hf : f < 8) : guardFlag f ∈ [3,7] := by
  simp [guardFlag]
  omega

variable (sel : List (List Nat)) (f : Nat)

theorem take_arrival (s t : Nat) (lag : t + 10 ≤ s) :
    take sel (s/4) f t = take sel (s/4) (arrivalFlag f) t := by
  unfold take arrivalFlag
  dsimp only
  split
  · rfl
  by_cases h : s/4-t/4 ≤ 3
  · rcases show s/4-t/4-1 = 1 ∨ s/4-t/4-1 = 2 by omega with e|e <;>
      rw [e] <;> split <;> split <;> first | rfl | omega
  simp [h]

theorem take_guard (t : Nat) :
    take sel 11 f t = take sel 11 (guardFlag f) t := by
  unfold take guardFlag
  dsimp only
  split
  · rfl
  by_cases h : 11-t/4 ≤ 3
  · rw [show 11-t/4-1 = 2 by omega]
    split <;> split <;> first | rfl | omega
  simp [h]

variable (K : Consts) (I : Inputs)

theorem site_arrival (s : Nat) :
    site K I sel s (s/4) f false = site K I sel s (s/4) (arrivalFlag f) false := by
  have eq : ((List.range 10).map fun i =>
      if s < 10+i then zero10 else take sel (s/4) f (s-(10+i))) =
      ((List.range 10).map fun i =>
      if s < 10+i then zero10 else take sel (s/4) (arrivalFlag f) (s-(10+i))) := by
    apply List.map_congr_left
    intro i _
    split
    · rfl
    exact take_arrival sel f _ _ (by omega)
  simp only [site,Bool.false_eq_true,if_false,eq]

theorem site_guard (s : Nat) :
    site K I sel s 11 f true = site K I sel s 11 (guardFlag f) true := by
  simp only [site,take_guard sel f]

#print axioms site_arrival
#print axioms site_guard
end Uniform2752InteriorBandRates
