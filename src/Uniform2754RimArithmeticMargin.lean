import Uniform2754RimArithmeticEndCross
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

/-- Allow a one-sided error of 2⁻⁵⁸ after skipping the first three columns. -/
def marginRow : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | m+1, d, z::zs, a::as, b::bs =>
      decide ((z*2^58+d)*b ≤ a*d*2^58) && marginRow m (d*256) zs as bs
  | _+1, _, _, _, _ => false

theorem marginRowSound {m d : ℕ} {zs as bs : List ℕ} (p : marginRow m d zs as bs = true)
    (h : ℕ) (hm : h < m) : 
    (get zs h * 2^58 + d * 256^h) * get bs h ≤ get as h * (d * 256^h) * 2^58 := by
  induction m generalizing d zs as bs h with
  | zero => omega
  | succ m ih =>
    cases zs with
    | nil => simp [marginRow] at p
    | cons z zs =>
      cases as with
      | nil => simp [marginRow] at p
      | cons a as =>
        cases bs with
        | nil => simp [marginRow] at p
        | cons b bs =>
          simp only [marginRow, Bool.and_eq_true, decide_eq_true_eq] at p
          cases h with
          | zero => simpa only [get,pow_zero,mul_one] using p.1
          | succ h => simpa only [get,pow_succ',mul_assoc] using ih p.2 h (by omega)

private theorem tail_get (xs : List ℕ) (i : ℕ) : get (xs.drop 3) i = get xs (i+3) := by
  cases xs with
  | nil => simp [get]
  | cons _ l =>
    cases l with
    | nil => simp [get]
    | cons _ r =>
      cases r <;> rfl

def marginTest (zs : Ledger) : Bool :=
  (List.range 76).all fun c =>
    marginRow (76-c) (paddedDen 78 3) ((lookup zs c).drop 3)
      ((lookup endpointNums c).drop 3) ((lookup endpointDens c).drop 3)

theorem marginSound {zs : Ledger} (p : marginTest zs = true)
    (c h : ℕ) (hc : c+h ≤ 78) (hh : 3 ≤ h) :
    (get (lookup zs c) h * 2^58 + paddedDen 78 h) * endpointDen c h ≤
      endpointNum c h * paddedDen 78 h * 2^58 := by
  obtain ⟨i,rfl⟩ : ∃ i, h = i+3 := ⟨h-3,by omega⟩
  unfold marginTest at p
  have e := marginRowSound (List.all_eq_true.mp p c (List.mem_range.mpr (by omega))) i (by omega)
  rw [tail_get,tail_get,tail_get,show paddedDen 78 3 * 256^i = paddedDen 78 (i+3) by
    unfold paddedDen
    rw [Nat.add_comm i 3,pow_add (256:ℕ) 3 i,mul_assoc]] at e
  exact e

theorem marginReceipt {zs : Ledger} (p : marginTest zs = true)
    (c h : ℕ) (hc : c+h ≤ 78) (hh : 3 ≤ h) :
    (get (lookup zs c) h : ℚ) / paddedDen 78 h + 1 / 2^58 ≤ limit sparseReceipt c h := by
  apply le_trans _ (endpoint_le c h hc)
  have hb := (endpoint_rounding c h hc).1
  have hd : (0:ℚ) < paddedDen 78 h := by unfold paddedDen; positivity
  unfold endpoint
  rw [div_add_div _ _ hd.ne' (by positivity),mul_one,
    div_le_div_iff₀ (by positivity) (by exact_mod_cast hb),← mul_assoc]
  exact_mod_cast marginSound p c h hc hh

#print axioms marginReceipt
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
