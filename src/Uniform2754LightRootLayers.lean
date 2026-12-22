import Uniform2754LightRootClosed

/-! UNTESTED. The stage zero root check reads only the first cube, and only its layers below ten, because the sample
clause is guarded by `9 < l`. `rootClosed_layers` transports `rootClosed` between two setups with the same numbers whose
first cubes agree on layers below ten; the middle cube is arbitrary. `rootTest_layers` is the stage zero test. No `sorry`. -/
namespace WarmCore.Intake.Light
open Token

variable {A B X Y : WarmCore.Cube} {u q e t : Nat}

theorem rootClosed_layers (a : ∀ l, l < 10 → A l = X l)
    (ok : rootClosed ⟨u,q,e,t,A,B⟩ = true) : rootClosed ⟨u,q,e,t,X,Y⟩ = true := by
  unfold rootClosed at ok ⊢
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro F hF
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok l hl) i hi) F hF
  rw [Bool.and_eq_true] at row ⊢
  refine ⟨row.1, ?_⟩
  rw [Bool.or_eq_true] at row ⊢
  rcases row.2 with h | h
  · exact Or.inl h
  · by_cases h9 : 9 < l
    · exact Or.inl (decide_eq_true h9)
    · refine Or.inr ?_
      have hd := of_decide_eq_true h
      refine decide_eq_true (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_eq ?_) _) hd)
      apply Flow.accumulate_congr
      intro n
      simp only [bounds, Setup.stage, ↓reduceIte]
      rw [a l (by omega)]

theorem rootClosed_layers_test (a : ∀ l, l < 10 → A l = X l)
    (ok : rootClosed ⟨u,q,e,t,A,B⟩ = true) : (⟨u,q,e,t,X,Y⟩ : Setup).test 0 = true :=
  rootClosed_test _ (rootClosed_layers a ok)

#print axioms rootClosed_layers
#print axioms rootClosed_layers_test
end WarmCore.Intake.Light
