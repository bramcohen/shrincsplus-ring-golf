import PathSum
namespace Short2755.Primary.Shared
set_option maxHeartbeats 2000000

-- Ordered pairs differing only in their last path bit form a matching.
-- Price one extra diagonal only on indices having a supported sibling.
def presentCost (p q : Path) : ℚ := if 0 < q.value then selfCost p else 0
theorem diagonal (p : Path) :
    lightPath p ^ 2 ≤ 4*d .equal * selfCost p := by
  have hd := (repricing .equal).1
  have hh := (compare p).2.2
  have h : selfCost p = heavyPath p + lightPath p ^ 2/(4*d .equal) := rfl
  rw [h]
  field_simp
  linarith only [mul_nonneg hd.le hh]

theorem matching (p q : Path) :
    2*lightPath p*lightPath q/(4*d .equal) ≤ presentCost p q + presentCost q p := by
  have hd := (repricing .equal).1
  have nn (a : Path) : 0 ≤ selfCost a := by
    by_contra! hn
    linarith only [diagonal a, mul_neg_of_pos_of_neg hd hn, sq_nonneg (lightPath a)]
  unfold presentCost
  split_ifs with h k
  · rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (lightPath p-lightPath q),diagonal p,diagonal q]
  · have hz : lightPath p = 0 := le_antisymm ((compare p).2.1.trans (le_of_not_gt k)) (compare p).1
    simpa [hz] using nn p
  · have hz : lightPath q = 0 := le_antisymm ((compare q).2.1.trans (le_of_not_gt h)) (compare q).1
    simpa [hz] using nn q
  · have hz : lightPath q = 0 := le_antisymm ((compare q).2.1.trans (le_of_not_gt h)) (compare q).1
    simp [hz]

theorem matchingSum (ps : List (Path × Path)) :
    (ps.map (fun a => 2*lightPath a.1*lightPath a.2/(4*d .equal))).sum ≤
    (ps.map (fun a => presentCost a.1 a.2 + presentCost a.2 a.1)).sum := by
  induction ps with
  | nil => simp
  | cons a ps ih => simpa using add_le_add (matching a.1 a.2) ih
#print axioms matchingSum
end Short2755.Primary.Shared
