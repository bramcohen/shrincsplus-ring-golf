import Uniform2752InteriorBandLateTree

/-! At the parent's age a hit in the left half forces the left
boundary, and a hit in the right half forces the right boundary. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.EndTree
set_option autoImplicit false

def Hit (h : ℕ) (y z : ℤ) := (2*y-1)*2^h ≤ z ∧ z < (2*y+1)*2^h

theorem force (h : ℕ) (x y z : ℤ) (b : ℕ) (bit : b ≤ 1)
    (lo : (2*x+b)*2^h ≤ z) (hi : z < (2*x+b+1)*2^h) (hit : Hit h y z) : y = x+b := by
  have p : 0 < (2:ℤ)^h := by positivity
  have a := (mul_lt_mul_iff_left₀ p).mp (lo.trans_lt hit.2)
  have d := (mul_lt_mul_iff_left₀ p).mp (hit.1.trans_lt hi)
  omega

def Full (P : Mark → Prop) (n i : ℕ) (x : ℤ) (h : ℕ) :=
  ∀ z : ℤ, x*2^h ≤ z → z < (x+1)*2^h →
    ∃ k, i ≤ k ∧ k < n ∧ ∃ y, P (k,y) ∧ Hit (n-k-1) y z

theorem half {P : Mark → Prop} {n i h : ℕ} {x : ℤ} (e : n = i+(h+1))
    (full : Full P n i x (h+1)) (b : ℕ) (bit : b ≤ 1) :
    P (i,x+b) ∨ Full P n (i+1) (2*x+b) h := by
  by_cases has : P (i,x+b)
  · exact Or.inl has
  right
  intro z lo hi
  have p : 0 ≤ (2:ℤ)^h := by positivity
  have l : x*2^(h+1) ≤ z := by
    rw [show x*2^(h+1) = (2*x)*2^h by ring]
    exact (mul_le_mul_of_nonneg_right (by omega) p).trans lo
  have r : z < (x+1)*2^(h+1) := by
    rw [show (x+1)*2^(h+1) = (2*x+2)*2^h by ring]
    exact hi.trans_le (mul_le_mul_of_nonneg_right (by omega) p)
  obtain ⟨k,ik,kn,y,hy,hz⟩ := full z l r
  rcases ik.eq_or_lt with eq|lt
  · subst k
    rw [show n-i-1=h by omega] at hz
    exact (has ((force h x y z b bit lo hi hz) ▸ hy)).elim
  exact ⟨k,lt,kn,y,hy,hz⟩

#print axioms half
end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
