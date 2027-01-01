import Uniform2752InteriorBandRates

/-! JointSiteTake2752 (carbon-2 M13-M16 handoff §1.2). A non-terminal site
at date `s ≤ t + 9` reads only selection vectors of slots before `t`, so it
is the same on the full selection list and on its first `t` entries. This
bridges `Cert.charge` (which reads `entry K P I (v.take t) t f`) and the full
`v` in `Cert.arrival`, `Cert.terminal`, `Cert.front` and `Cert.firstAge`. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

theorem take_prefix (sel : List (List Nat)) (block flags t m : Nat) (h : m < t) :
    take (sel.take t) block flags m = take sel block flags m := by
  unfold take
  simp only [List.getD, List.getElem?_take, if_pos h]

theorem site_take (K : Consts) (I : Inputs) (sel : List (List Nat)) (t s block flags : Nat)
    (h : s ≤ t + 9) :
    site K I (sel.take t) s block flags false = site K I sel s block flags false := by
  have rows : ((List.range 10).map fun i =>
      if s < 10 + i then zero10 else take (sel.take t) block flags (s - (10 + i))) =
      (List.range 10).map fun i =>
      if s < 10 + i then zero10 else take sel block flags (s - (10 + i)) := by
    refine List.map_congr_left fun i _ => ?_
    split
    · rfl
    · exact take_prefix sel block flags t _ (by omega)
  unfold site
  simp only [Bool.false_eq_true, if_false]
  rw [rows]

#print axioms take_prefix
#print axioms site_take
end Uniform2752InteriorBandRates
