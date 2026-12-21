import Uniform2754IncompleteD1Anchors

namespace Uniform2754.D1.Fresh

theorem drawAll (c k a : ℕ) : Shape c (draw k a) := by
  refine ⟨drawMono k a,?_⟩
  intro i j _ le
  by_cases h : k ≤ i
  · exact drawRising k a i j h le
  have e : draw k a (i+1) = draw k a i := by
    unfold draw
    rw [show i+1-k = 0 by omega,show i-k = 0 by omega]
  rw [e,sub_self]
  exact sub_nonneg.mpr (drawMono k a (Nat.le_succ _))

theorem Shape.product {c : ℕ} {f g : ℕ → ℚ} (a : Shape c f) (b : Shape c g)
    (hf : ∀ q, 0 ≤ f q) (hg : ∀ q, 0 ≤ g q) :
    Shape c (fun q => f q * g q) := by
  refine ⟨fun i j le => mul_le_mul (a.mono le) (b.mono le) (hg i) (hf j),?_⟩
  intro i j hi le
  have h1 := mul_le_mul (a.convex i j hi le) (b.mono (Nat.succ_le_succ le))
    (hg (i+1)) (sub_nonneg.mpr (a.mono (Nat.le_succ j)))
  have h2 := mul_le_mul (a.mono le) (b.convex i j hi le)
    (sub_nonneg.mpr (b.mono (Nat.le_succ i))) (hf j)
  linarith

theorem Shape.add {c : ℕ} {f g : ℕ → ℚ} (a : Shape c f) (b : Shape c g) :
    Shape c (fun q => f q + g q) := by
  refine ⟨fun _ _ le => add_le_add (a.mono le) (b.mono le),?_⟩
  intro i j hi le
  linarith [a.convex i j hi le,b.convex i j hi le]

#print axioms Shape.product
#print axioms drawAll
end Uniform2754.D1.Fresh
