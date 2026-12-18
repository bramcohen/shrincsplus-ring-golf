import PairBins
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def radix : ℤ := 268435456

theorem uniqueDigits (n : ℕ) (a : ℕ → ℤ)
    (small : ∀ i, |a i| < radix)
    (eq : ∑ i ∈ range n, a i * radix ^ i = 0) :
    ∀ i < n, a i = 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hr : 0 < radix := by decide
    rw [sum_range_succ'] at eq
    simp only [pow_succ,←mul_assoc,←sum_mul,pow_zero,mul_one] at eq
    have dvd : radix ∣ a 0 := by
      refine ⟨-(∑ i ∈ range n, a (i+1) * radix ^ i), ?_⟩
      rw [mul_neg,mul_comm]
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)
    have h0 : a 0 = 0 := by
      by_contra ne
      have dabs : radix ∣ |a 0| := by
        rcases le_total 0 (a 0) with h|h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_nonpos h]
          exact dvd_neg.mpr dvd
      exact (not_le_of_gt (small 0)) (Int.le_of_dvd (abs_pos.mpr ne) dabs)
    rw [h0,add_zero] at eq
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih (fun j => a (j+1)) (fun j => small _) ((mul_eq_zero.mp eq).resolve_right hr.ne') i (by omega)

def sgn (a : Atom) : ℤ :=
  (if a.2.1 then -1 else 1) * (if a.2.2.1 then -1 else 1) * (if a.2.2.2 then -1 else 1)
def raw (k : ℕ) : ℤ := ∑ a : Atom, ∑ b : Atom,
  if k = countBoth a b then sgn a * sgn b else 0

theorem absSign (a : Atom) : |sgn a| = 1 := by
  unfold sgn
  split_ifs <;> norm_num

theorem rawBound (k : ℕ) : |raw k| ≤ 66585600 := by
  have card : Fintype.card Atom = 8160 := by
    unfold Atom
    rw [Fintype.card_prod,size]
    decide
  unfold raw
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : Atom, ∑ _b : Atom, (1:ℤ) := by
      apply sum_le_sum
      intro a _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b _
      split
      · rw [abs_mul,absSign,absSign,mul_one]
      · norm_num
    _ = _ := by simp only [sum_const,card_univ,card,nsmul_eq_mul]; norm_num

def part (k : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map fun p => if k = p.2 then p.1 else 0).sum

theorem partBound (k : ℕ) (xs : List (ℕ × ℕ)) : part k xs ≤ (xs.map Prod.fst).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons p ps ih =>
    unfold part at *
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> simp) ih

def diff (k : ℕ) : ℤ := raw k - (part k positive : ℤ) + part k negative

theorem small (k : ℕ) : |diff k| < radix := by
  have p := (partBound k positive).trans (show (positive.map Prod.fst).sum ≤ 66585600 by decide +kernel)
  have m := (partBound k negative).trans (show (negative.map Prod.fst).sum ≤ 66585600 by decide +kernel)
  have b := abs_le.mp (rawBound k)
  unfold diff radix
  rw [abs_lt]
  omega

#print axioms small
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
