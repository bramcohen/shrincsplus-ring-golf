import Uniform2754LightRootClip

namespace WarmCore.Intake.Light.Stream

variable {u q e t : Nat} {A B X Y : Cube}

theorem state_layers (a : ∀ l, l < 10 → A l = X l)
    (b : ∀ l, l < 10 → B l = Y l) (n : Nat) :
    Setup.state ⟨u,q,e,t,A,B⟩ n = Setup.state ⟨u,q,e,t,X,Y⟩ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Setup.state, Setup.state, ih]
    apply clip_congr
    intro l i g F G hl
    have st : Setup.stage ⟨u,q,e,t,A,B⟩ n l = Setup.stage ⟨u,q,e,t,X,Y⟩ n l := by
      by_cases h : n = 0
      · simpa only [Setup.stage, if_pos h] using a l hl
      · simpa only [Setup.stage, if_neg h] using b l hl
    simp only [Setup.rank, rows, Flow.price, Flow.memo_eq]
    unfold pairs
    rw [st]

#print axioms state_layers
end WarmCore.Intake.Light.Stream
