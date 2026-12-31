import Uniform2752InteriorBandTargets
import Mathlib.Tactic

/-! Paired flags and changes for InteriorSuffixRound2752. -/
namespace Uniform2752InteriorBandTargets
open Uniform2752InteriorBandValue
set_option autoImplicit false

abbrev PairLE (p : ℚ × ℚ) (v : ℕ × ℕ) := p.1 ≤ v.1 ∧ p.2 ≤ v.2
abbrev VecLE := List.Forall₂ PairLE
abbrev KeysLE {α β : Type} (R : α → β → Prop) :=
  List.Forall₂ (fun a : ℕ × α => fun b : ℕ × β => a.1 = b.1 ∧ R a.2 b.2)
abbrev FlagsLE := KeysLE VecLE
abbrev ChangesLE := KeysLE FlagsLE
abbrev StateLE (s : QFlags × QChanges) (t : Flags × Changes) :=
  FlagsLE s.1 t.1 ∧ ChangesLE s.2 t.2

theorem vec_at {v : QVec} {w : Vec} (h : VecLE v w) (i : ℕ) :
    PairLE (qat v i) (at0 w i) := by
  induction h generalizing i with
  | nil => cases i <;> simp [PairLE, qat, at0, List.getD]
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ j => exact ih j

theorem read_le {V : QFlags} {W : Flags} (h : FlagsLE V W) (f : ℕ)
    {v : QVec} {w : Vec} (base : VecLE v w) :
    VecLE ((qlookup V f).getD v) ((lookup W f).getD w) := by
  induction h with
  | nil => exact base
  | cons h _ ih =>
    simp only [qlookup, lookup, List.find?_cons, h.1]
    split
    · rename_i test
      simpa only [test] using h.2
    · rename_i test
      simpa only [test, qlookup, lookup] using ih

#print axioms vec_at
#print axioms read_le
end Uniform2752InteriorBandTargets
