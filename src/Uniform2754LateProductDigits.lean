import Mathlib.Data.Nat.Basic

/-! Carry-free operations on bounded fields of a natural number. -/
namespace Uniform2754.LateProduct.Digits

def get (b x i : ℕ) := x / b^i % b

variable {b x y i : ℕ}

@[simp] theorem first (b x : ℕ) : get b x 0 = x % b := by simp [get]

theorem succ (b x i : ℕ) : get b x (i+1) = get b (x/b) i := by
  rw [get,get,Nat.pow_succ,Nat.mul_comm (b^i) b,Nat.div_div_eq_div_mul]

theorem split (hb : 0 < b) {a c : ℕ} (h : x = a + b*c) (ha : a < b) :
    x%b = a ∧ x/b = c := by
  subst x
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ha,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem add (hb : 0 < b) (fit : ∀ j ≤ i, get b x j + get b y j < b) :
    get b (x+y) i = get b x i + get b y i := by
  induction i generalizing x y with
  | zero =>
    have low := fit 0 le_rfl
    simp only [first] at low ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt low]
  | succ i ih =>
    have low := fit 0 (Nat.zero_le _)
    simp only [first] at low
    have eq : x+y = x%b+y%b+b*(x/b+y/b) := by
      rw [Nat.mul_add]
      have := Nat.mod_add_div x b
      have := Nat.mod_add_div y b
      omega
    rw [succ,succ,succ,(split hb eq low).2]
    exact ih fun j hj => by simpa only [succ] using fit (j+1) (by omega)

theorem times (hb : 0 < b) (fit : ∀ j ≤ i, get b x j * y < b) :
    get b (x*y) i = get b x i * y := by
  induction i generalizing x with
  | zero =>
    have low := fit 0 le_rfl
    simp only [first] at low ⊢
    rw [← Nat.mod_mul_mod,Nat.mod_eq_of_lt low]
  | succ i ih =>
    have low := fit 0 (Nat.zero_le _)
    simp only [first] at low
    have eq : x*y = x%b*y+b*(x/b*y) := by
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
    rw [succ,succ,(split hb eq low).2]
    exact ih fun j hj => by simpa only [succ] using fit (j+1) (by omega)

theorem lower (hb : 0 < b) (h : y%b ≤ x%b) (le : y ≤ x) :
    (x-y)%b = x%b-y%b ∧ (x-y)/b = x/b-y/b := by
  have q : y/b ≤ x/b := Nat.div_le_div_right le
  have monotone := Nat.mul_le_mul_left b q
  apply split hb
  · rw [Nat.mul_sub]
    have := Nat.mod_add_div x b
    have := Nat.mod_add_div y b
    omega
  exact lt_of_le_of_lt (Nat.sub_le ..) (Nat.mod_lt _ hb)

theorem sub (hb : 0 < b) (le : y ≤ x) (fit : ∀ j ≤ i, get b y j ≤ get b x j) :
    get b (x-y) i = get b x i - get b y i := by
  induction i generalizing x y with
  | zero =>
    have low := fit 0 le_rfl
    simp only [first] at low ⊢
    exact (lower hb low le).1
  | succ i ih =>
    have low := fit 0 (Nat.zero_le _)
    simp only [first] at low
    rw [succ,succ,succ,(lower hb low le).2]
    exact ih (Nat.div_le_div_right le) fun j hj => by
      simpa only [succ] using fit (j+1) (by omega)

theorem mask (d x y i : ℕ) :
    get (2^d) (x &&& y) i = get (2^d) x i &&& get (2^d) y i := by
  simp only [get,←Nat.pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

end Uniform2754.LateProduct.Digits
