import Uniform2754RimArithmeticEnd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

/-- Cross-multiply an entire row, incrementing the exponent of 256 at each column. -/
def crossRow : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | m+1, d, z::zs, a::as, b::bs =>
      decide (z*b ≤ a*d) && crossRow m (d*256) zs as bs
  | _+1, _, _, _, _ => false

theorem crossRowSound {m d : ℕ} {zs as bs : List ℕ} (p : crossRow m d zs as bs = true)
    (h : ℕ) (hm : h < m) : get zs h * get bs h ≤ get as h * (d * 256^h) := by
  induction m generalizing d zs as bs h with
  | zero => omega
  | succ m ih =>
    cases zs with
    | nil => simp [crossRow] at p
    | cons z zs =>
      cases as with
      | nil => simp [crossRow] at p
      | cons a as =>
        cases bs with
        | nil => simp [crossRow] at p
        | cons b bs =>
          simp only [crossRow, Bool.and_eq_true, decide_eq_true_eq] at p
          cases h with
          | zero => simpa only [get,pow_zero,mul_one] using p.1
          | succ h => simpa only [get,pow_succ',mul_assoc] using ih p.2 h (by omega)

def paddedDen (n h : ℕ) : ℕ := (1020 * 32400^2)^(n+1) * 256^h

def crossTest (n : ℕ) (zs : Ledger) : Bool :=
  (List.range (n+1)).all fun c =>
    crossRow (n+1-c) ((1020 * 32400^2)^(n+1)) (lookup zs c)
      (lookup endpointNums c) (lookup endpointDens c)

theorem crossSound {n : ℕ} {zs : Ledger} (p : crossTest n zs = true)
    (c h : ℕ) (hc : c+h ≤ n) :
    get (lookup zs c) h * endpointDen c h ≤ endpointNum c h * paddedDen n h := by
  unfold crossTest at p
  exact crossRowSound (List.all_eq_true.mp p c (List.mem_range.mpr (by omega))) h (by omega)

theorem crossReceipt {n : ℕ} {zs : Ledger} (p : crossTest n zs = true)
    (c h : ℕ) (hc : c+h ≤ n) (hn : n ≤ 78) :
    (get (lookup zs c) h : ℚ) / paddedDen n h ≤ limit sparseReceipt c h := by
  apply le_trans _ (endpoint_le c h (by omega))
  have hb := (endpoint_rounding c h (by omega)).1
  unfold endpoint
  rw [div_le_div_iff₀ (by unfold paddedDen; positivity) (by exact_mod_cast hb)]
  exact_mod_cast crossSound p c h hc

#print axioms crossReceipt
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
