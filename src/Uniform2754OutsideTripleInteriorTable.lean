import Uniform2754OutsideTripleInteriorEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
open Finset Interior.Schedule
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

/-- Exact recurrence, with the remaining helpers as the recursion argument.
Reaching the final test pays one only for lengths at least four. -/
def value (n j : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, b, _ => if 62 ≤ b ∧ 4 ≤ n then 1 else 0
  | r+1, b, p =>
    if 62 ≤ b then (if 4 ≤ n-(r+1) then 1 else 0)
    else min 1 (envelope n j (n-(r+1)) b p (fun z => value n j r z (b+1)))

private theorem rateNN (n j d : ℕ) (e : Token) : 0 ≤ rate n j d e := by
  let v := duration j e.1
  have lv : 7 ≤ v := by unfold v duration;omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have nn : 0 ≤ unit 11 v := by interval_cases v <;> norm_num [unit]
  have lo : unit 11 v ≤ unit 9 v := by interval_cases v <;> norm_num [unit]
  have hi : unit 11 v ≤ unit 10 v := by interval_cases v <;> norm_num [unit]
  exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) nn) (sub_nonneg.mpr lo))
    (sub_nonneg.mpr hi)

private theorem valueNN (n j r b p : ℕ) : 0 ≤ value n j r b p := by
  cases r with
  | zero => rw [value];exact ite_nonneg zero_le_one le_rfl
  | succ r =>
    rw [value]
    refine ite_nonneg (ite_nonneg zero_le_one le_rfl) (le_min zero_le_one ?_)
    exact sum_nonneg fun _ _ => mul_nonneg (spacedNN _ _ _) (rateNN _ _ _ _)

def checked (n j : ℕ) : GroupTable n j where
  price d b p := value n j (n-d) b p
  nn _ _ _ := valueNN _ _ _ _ _
  close := by
    intro d b p hd lo hi
    cases eq : n-d with
    | zero => rw [value,if_pos ⟨hi,by omega⟩]
    | succ r => rw [value,if_pos hi,if_pos (by omega)]
  step := by
    intro d b p hd hb _
    have eq : n-d=n-(d+1)+1 := by omega
    have sch : value n j (n-d) b p =
        min 1 (envelope n j d b p (fun z => value n j (n-(d+1)) z (b+1))) := by
      rw [eq,value,if_neg (by omega),show n-(n-(d+1)+1)=d by omega]
    rw [sch]
    by_cases large : 1 ≤ envelope n j d b p (fun z => value n j (n-(d+1)) z (b+1))
    · exact Or.inl (le_min le_rfl large)
    right
    intro A g _ gn cap
    rw [min_eq_right (le_of_not_ge large)]
    exact priceStep _ A g gn cap

def multiplier (n j : ℕ) : ℚ := value n j n 0 0

theorem root (n j : ℕ) : (checked n j).price 0 0 0 = multiplier n j := rfl

#print axioms checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
