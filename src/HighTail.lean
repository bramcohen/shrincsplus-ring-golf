import RootCountSingle
namespace Short2755.Primary.RootGame.HighTail
open Windows Distinct CountCert Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

theorem monotone {p : ℚ} (lp : 0 ≤ p) (up : p ≤ 1) {f g : ℕ → ℚ}
    (h : ∀ i, f i ≤ g i) (n i : ℕ) : single p f n i ≤ single p g n i := by
  induction n generalizing i with
  | zero => exact h _
  | succ n ih =>
    rw [single,single]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr up))
      (mul_le_mul_of_nonneg_left (ih _) lp)

theorem linear (p : ℚ) (f g : ℕ → ℚ) (n i : ℕ) :
    single p (fun j => f j + g j) n i = single p f n i + single p g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [single,single,single,ih,ih]; ring

def mark (m i : ℕ) : ℚ := i.choose m

theorem shift (p : ℚ) (m n i : ℕ) :
    single p (mark (m+1)) n (i+1) =
    single p (mark (m+1)) n i + single p (mark m) n i := by
  induction n generalizing i with
  | zero => simp only [single,mark,Nat.choose_succ_succ,Nat.cast_add,add_comm]
  | succ n ih =>
    rw [single,single,single,ih (i+1)]
    have a := ih i
    linear_combination (1-p)*a

theorem factorial (p : ℚ) (n m : ℕ) :
    single p (mark m) n 0 = (n.choose m:ℚ)*p^m := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [single,mark]
  | succ n ih =>
    cases m with
    | zero =>
      have c (n i : ℕ) : single p (mark 0) n i = 1 := by
        induction n generalizing i with
        | zero => simp [single,mark]
        | succ n ih => rw [single,ih,ih]; ring
      simp only [c,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one]
    | succ m =>
      rw [single,shift p m n 0,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem tail {p : ℚ} (lp : 0 ≤ p) (up : p ≤ 1) (n m : ℕ) :
    single p (fun i => if m ≤ i then 1 else 0) n 0 ≤
      (n*p)^m / (m.factorial:ℚ) := by
  have h (i : ℕ) : (if m ≤ i then (1:ℚ) else 0) ≤ mark m i := by
    unfold mark
    split
    · rename_i a
      exact_mod_cast Nat.choose_pos a
    · positivity
  apply (monotone lp up h n 0).trans
  rw [factorial,mul_pow,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div m n) (pow_nonneg lp _)
#print axioms tail
end
end Short2755.Primary.RootGame.HighTail
