import Uniform2754LightStateLayers

namespace WarmCore.Intake.Light.Stream

variable {u q e t : Nat} {A B X Y : Cube}

theorem test_layers (a : ∀ l, l < 10 → A l = X l)
    (b : ∀ l, l < 10 → B l = Y l) (n : Nat) :
    Setup.test ⟨u,q,e,t,A,B⟩ n = Setup.test ⟨u,q,e,t,X,Y⟩ n := by
  unfold Setup.test
  rw [state_layers a b n]
  unfold guards
  apply congrArg (List.all (List.range (q+1)))
  funext l
  by_cases hl : 9 < l
  · simp only [decide_eq_true hl, Bool.true_or]
  have st : Setup.stage ⟨u,q,e,t,A,B⟩ n l = Setup.stage ⟨u,q,e,t,X,Y⟩ n l := by
    by_cases h : n = 0
    · simpa only [Setup.stage, if_pos h] using a l (by omega)
    · simpa only [Setup.stage, if_neg h] using b l (by omega)
  unfold Flow.enough bounds
  rw [st]

#print axioms test_layers
end WarmCore.Intake.Light.Stream
