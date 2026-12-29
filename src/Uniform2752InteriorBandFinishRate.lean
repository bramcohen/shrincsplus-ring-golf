import Uniform2752InteriorBandWindowRate
import Uniform2752InteriorBandRoundPrice

/-! The remaining fields of the rate table cover all arrival
dates, both guard flags, and the two first-root windows. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
set_option autoImplicit false

variable {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)}

theorem Cert.arrival (h : Cert K P I v) (i : Fin 4) (s : ℕ) (hs : s < 44) :
    ((rates K P I).arrivals.getD i.val []).getD s 0 =
      site K I v s (s/4) (2*i.val+1) false := by
  rw [rates_of_cert h]
  have eq : ∀ j : Fin 4, ([1,3,5,7].map (fun f =>
      (List.range 44).map fun t => site K I v t (t/4) f false)).getD j.val [] =
      (List.range 44).map (fun t => site K I v t (t/4) (2*j.val+1) false) := by
    intro j
    fin_cases j <;> rfl
  simp only [finish,eq i,lookup_range _ _ hs]

theorem Cert.terminal (h : Cert K P I v) (u : 0 < K.u) (i : Fin 2) :
    (site K I v 44 11 (4*i.val+3) true : ℚ) / K.u ≤
      ((rates K P I).guard.getD i.val 0 : ℚ) := by
  rw [rates_of_cert h]
  have b := Fees.round_up (site K I v 44 11 (4*i.val+3) true) K.u u
  fin_cases i <;> exact b

def frontBound (K : Consts) (I : Inputs) (v : List (List ℕ)) (f start stop : ℕ) :=
  cdiv (vmax ((List.range (stop-start)).map fun i =>
    site K I v (start+i) (I.j/4) f false)) K.u

theorem front_le (u : 0 < K.u) (I : Inputs) (v : List (List ℕ)) (f start stop s : ℕ)
    (lo : start ≤ s) (hi : s < stop) :
    (site K I v s (I.j/4) f false : ℚ) / K.u ≤ frontBound K I v f start stop := by
  unfold frontBound
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_vmax ?_)) (by positivity))
    (Fees.round_up _ _ u)
  exact List.mem_map.mpr ⟨s-start,List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le lo]⟩

def cut (I : Inputs) := 4*(I.j/4) + 11
def stop (I : Inputs) := I.j + (if I.triple then 3 else 10)

theorem Cert.front (h : Cert K P I v) (u : 0 < K.u) (f : ℕ) (hf : f < 8)
    (s : ℕ) (lo : I.j < s) (hi : s < stop I) :
    let p := (rates K P I).front.getD f (0,0)
    (site K I v s (I.j/4) f false : ℚ) / K.u ≤ (if s < cut I then p.1 else p.2 : ℕ) := by
  rw [rates_of_cert h]
  simp only [finish,lookup_range _ _ hf]
  split
  · exact front_le u I v f (I.j+1) (min (stop I) (cut I)) s lo (by omega)
  exact front_le u I v f (cut I) (stop I) s (by omega) hi

#print axioms Cert.front
#print axioms Cert.terminal
#print axioms Cert.arrival
end Uniform2752InteriorBandRates
