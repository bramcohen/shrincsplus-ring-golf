import Mathlib

/-! A list packed at a uniform radix has its original entries as
digits when each entry fits. The radix may be one for all-zero rows. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
set_option autoImplicit false

def encode (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => a + b * encode b xs

theorem digit (b : ℕ) (xs : List ℕ) (ok : ∀ a ∈ xs, a < b)
    (i : ℕ) (hi : i < xs.length) : encode b xs / b^i % b = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    have ha := ok a (by simp)
    cases i with
    | zero =>
      rw [encode,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
      rfl
    | succ i =>
      rw [encode,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt ha,zero_add,List.getElem_cons_succ]
      exact ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)) i _

theorem linear (b : ℕ) {X : Type} (l : List X) (v : X → ℕ) (n : ℕ) :
    ((l.zipIdx n).map fun p => v p.1 * b^p.2).sum = b^n * encode b (l.map v) := by
  induction l generalizing n with
  | nil => simp [encode]
  | cons a l ih =>
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih,List.map_cons,encode,pow_succ]
    ring

theorem sum_encode (b : ℕ) {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → ℕ) :
    (ys.map fun y => encode b (xs.map fun x => f x y)).sum =
      encode b (xs.map fun x => (ys.map (f x)).sum) := by
  induction xs with
  | nil => simp [encode]
  | cons a xs ih =>
    rw [List.map_cons,encode,← ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,encode] at ih ⊢
      rw [ih]
      ring

#print axioms digit
#print axioms sum_encode
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
