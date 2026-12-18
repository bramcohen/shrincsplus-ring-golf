import Bridge
namespace Short2755.Credit
open ContactSchedule
theorem uniform (k : ℕ) (xs : List Ticket) (h : ∀ b ∈ xs, k ≤ gain b.gaps) :
    (xs.map discounted).sum ≤ (xs.map refCost).sum / (2:ℚ)^k := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,add_div]
    refine add_le_add ?_ (ih fun c hc => h c (by simp [hc]))
    have hb := b.nonneg
    exact div_le_div_of_nonneg_left (by unfold refCost; positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (h b (by simp)))

def ofReserve (p o a s r : ℚ) (k : ℕ) (xs : List Ticket)
    (hr : 0 ≤ r) (cover : p ≤ o + (xs.map ring).sum + r)
    (budget : (xs.map refCost).sum ≤ a)
    (gaps : ∀ b ∈ xs, k ≤ gain b.gaps)
    (reserve : r ≤ (s - 1/(2:ℚ)^k)*a) : Cover p o a s where
  tickets := xs
  residual := r
  nonneg := hr
  cover := cover
  room := by
    have hd := (uniform k xs gaps).trans (div_le_div_of_nonneg_right budget (by positivity))
    calc
      _ ≤ a / (2:ℚ)^k + (s - 1/(2:ℚ)^k)*a := add_le_add hd reserve
      _ = _ := by ring

theorem fractions :
    (1/2 - 1/(2:ℚ)^2 = 1/4) ∧ (1/4 - 1/(2:ℚ)^4 = 3/16) ∧
    (45/100 - 1/(2:ℚ)^2 = 1/5) ∧ ( (45/100:ℚ)^2 - 1/2^4 = 14/100) := by norm_num
#print axioms ofReserve
end Short2755.Credit
