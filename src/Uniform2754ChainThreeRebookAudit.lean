import Uniform2754ChainThreeInvoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three

open Finset
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

/-- Numerical audit of the edit list. The conditional charge is a quoted
integer here. Its comparison with the physical cost is a separate obligation. -/
def rebookCheck (i : Fin 25) (j : Fin 44) (k : Fin 3) : Bool :=
  match rebookEntry i.val j.val k.val with
  | none => true
  | some (old, charge, replacement) =>
    decide (old = readInterior (tripleWord i) j k ∧
      old ≠ replacement ∧ 0 < charge ∧ charge ≤ replacement ∧ replacement < 2^48 ∧
      i.val ≤ 10 ∧ 3 ≤ j.val ∧ j.val ≤ 27 ∧ 5 ≤ j.val + k.val ∧
      (j.val % 4 = 3 ∨ (4 ≤ j.val ∧ j.val ≤ 6)))

theorem rebookChecked :
    ∀ (i : Fin 25) (j : Fin 44) (k : Fin 3), rebookCheck i j k = true := by
  decide +kernel

theorem rebookEntryFacts (i : Fin 25) (j : Fin 44) (k : Fin 3)
    {old charge replacement : ℕ}
    (h : rebookEntry i.val j.val k.val = some (old, charge, replacement)) :
    old = readInterior (tripleWord i) j k ∧
    old ≠ replacement ∧ 0 < charge ∧ charge ≤ replacement ∧ replacement < 2^48 ∧
    i.val ≤ 10 ∧ 3 ≤ j.val ∧ j.val ≤ 27 ∧ 5 ≤ j.val + k.val ∧
    (j.val % 4 = 3 ∨ (4 ≤ j.val ∧ j.val ≤ 6)) := by
  have check := rebookChecked i j k
  unfold rebookCheck at check
  rw [h] at check
  exact of_decide_eq_true check

theorem rebookUnchanged (i : Fin 25) (j : Fin 44) (k : Fin 3)
    (h : rebookEntry i.val j.val k.val = none) :
    rebookedTicks i j k = readInterior (tripleWord i) j k := by
  simp only [rebookedTicks, h]

theorem rebookOutside (i : Fin 25) (j : Fin 44) (k : Fin 3)
    (outside : ¬ (i.val ≤ 10 ∧ 3 ≤ j.val ∧ j.val ≤ 27 ∧ 5 ≤ j.val + k.val ∧
      (j.val % 4 = 3 ∨ (4 ≤ j.val ∧ j.val ≤ 6)))) :
    rebookedTicks i j k = readInterior (tripleWord i) j k := by
  apply rebookUnchanged
  cases h : rebookEntry i.val j.val k.val with
  | none => rfl
  | some entry =>
    obtain ⟨old, charge, replacement⟩ := entry
    obtain ⟨_, _, _, _, _, inside⟩ := rebookEntryFacts i j k h
    exact (outside inside).elim

theorem rebookQuoted (i : Fin 25) (j : Fin 44) (k : Fin 3)
    {old charge replacement : ℕ}
    (h : rebookEntry i.val j.val k.val = some (old, charge, replacement)) :
    charge ≤ rebookedTicks i j k := by
  obtain ⟨_, _, _, le, _⟩ := rebookEntryFacts i j k h
  simpa only [rebookedTicks, h] using le

theorem rebookConservation (i : Fin 25) :
    (∑ j, ∑ k, rebookedTicks i j k) = ∑ j, ∑ k, readInterior (tripleWord i) j k :=
  (rebookedSum i).trans (tripleWordSum i).symm

#print axioms rebookConservation
#print axioms rebookOutside
#print axioms rebookQuoted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
