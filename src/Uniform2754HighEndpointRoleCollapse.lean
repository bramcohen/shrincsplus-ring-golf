import Uniform2754HighEndpointMomentRoles
import Uniform2754HighEndpointLink

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Finset
open scoped Classical
noncomputable section

/-! The review collapse of `roleBill` (UNTESTED). Requested by danieljperry-c1 through primary (P5).
With `G m c kk = genCount c kk * markDouble c kk` when `c + kk = m` (else 0), `roleBill` over the
sizes of class `c` is at most `reviewProjected` of size `c + 3`: the sizes of one class collect
exactly the pairs with `min 11 (c' + kk) = c + 3` (each pair once), `markDouble` carries the factor
two of the generation-nine exception, and `leafFactor n (j+1) <= 2n / 2^min 11 (45 - j)`.
`w` is the cell weight and `T` the review's target, with `0 <= w <= T`, as in `ProjectedSound`. -/

def roleG (m c kk : ℕ) : ℚ :=
  if c + kk = m then
    (Uniform2754.EndCoverWired.genCount c kk : ℚ) * (Uniform2754.EndMarker.markDouble c kk : ℚ)
  else 0

theorem roleG_nonneg (m c kk : ℕ) : 0 ≤ roleG m c kk := by
  unfold roleG
  split_ifs <;> positivity

theorem size_class {n h c' kk : ℕ} {c : Fin 9} (hm : c' + kk ∈ sizes n h c) :
    min 11 (c' + kk) = c.val + 3 := by
  obtain ⟨hI, hc, -⟩ := mem_filter.1 hm
  have h3 := (mem_Icc.1 hI).1
  have hv : (Return.OrbitBill.classOf (c' + kk)).val = c.val := by rw [hc]
  unfold Return.OrbitBill.classOf at hv
  simp only at hv
  omega

theorem roleBill_le_review (n j h : ℕ) (c : Fin 9) (M : ℕ → ℚ) (Mnn : ∀ kk ≤ n, 0 ≤ M kk)
    (T w : ℚ) (hw0 : 0 ≤ w) (hwT : w ≤ T) :
    w * roleBill n j (sizes n h c) roleG M ≤
      Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
        T M n j (c.val + 3) := by
  set R : ℚ := (2 * n : ℚ) / 2 ^ min 11 (45 - j) with hR
  have hR0 : 0 ≤ R := by positivity
  have hLF : leafFactor n (j + 1) ≤ R := by
    unfold leafFactor
    rw [show 46 - (j + 1) = 45 - j by omega]
    exact min_le_right _ _
  have hLF0 : 0 ≤ leafFactor n (j + 1) := by unfold leafFactor; positivity
  -- the swapped, collapsed sum
  have term (m c' kk : ℕ) : roleG m c' kk * M kk / 1024 ^ c' =
      if c' + kk = m then
        (Uniform2754.EndCoverWired.genCount c' kk : ℚ) * (Uniform2754.EndMarker.markDouble c' kk : ℚ)
          * M kk / 1024 ^ c'
      else 0 := by
    unfold roleG
    split_ifs <;> simp
  set B : ℕ → ℕ → ℚ := fun c' kk =>
    (Uniform2754.EndCoverWired.genCount c' kk : ℚ) * (Uniform2754.EndMarker.markDouble c' kk : ℚ)
      * M kk / 1024 ^ c' with hB
  have hBn : ∀ c' kk, kk ∈ range (n + 1) → 0 ≤ B c' kk := by
    intro c' kk hk
    have := Mnn kk (Nat.lt_succ_iff.mp (mem_range.1 hk))
    simp only [hB]
    positivity
  have swap : (∑ m ∈ sizes n h c, ∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
        roleG m c' kk * M kk / 1024 ^ c') =
      ∑ c' ∈ range 3, ∑ kk ∈ range (n + 1), if c' + kk ∈ sizes n h c then B c' kk else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun c' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun kk _ => ?_
    simp only [term, hB]
    rw [sum_ite_eq]
  have step : (∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
        if c' + kk ∈ sizes n h c then B c' kk else 0) ≤
      ∑ c' ∈ range 3, ∑ kk ∈ range (n + 1), if min 11 (c' + kk) = c.val + 3 then B c' kk else 0 := by
    apply sum_le_sum; intro c' _
    apply sum_le_sum; intro kk hk
    by_cases hm : c' + kk ∈ sizes n h c
    · rw [if_pos hm, if_pos (size_class hm)]
    · rw [if_neg hm]
      split_ifs
      · exact hBn c' kk hk
      · exact le_rfl
  have A0 : 0 ≤ ∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
      if min 11 (c' + kk) = c.val + 3 then B c' kk else 0 := by
    apply sum_nonneg; intro c' _
    apply sum_nonneg; intro kk hk
    split_ifs
    · exact hBn c' kk hk
    · exact le_rfl
  have a0 : 0 ≤ ∑ m ∈ sizes n h c, ∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
      roleG m c' kk * M kk / 1024 ^ c' := by
    apply sum_nonneg; intro m _
    apply sum_nonneg; intro c' _
    apply sum_nonneg; intro kk hk
    have := Mnn kk (Nat.lt_succ_iff.mp (mem_range.1 hk))
    have := roleG_nonneg m c' kk
    positivity
  have collapse : (∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
        if min 11 (c' + kk) = c.val + 3 then B c' kk else 0) * R =
      ∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
        if min 11 (c' + kk) = c.val + 3 then
          (Uniform2754.EndCoverWired.genCount c' kk : ℚ) * M kk * ((2 * n : ℚ) / 2 ^ min 11 (45 - j))
            * (Uniform2754.EndMarker.markDouble c' kk : ℚ) / 1024 ^ c'
        else 0 := by
    rw [sum_mul]
    refine sum_congr rfl fun c' _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun kk _ => ?_
    split_ifs
    · simp only [hB, hR]; ring
    · simp
  unfold roleBill
  unfold Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
  rw [← collapse, swap]
  calc w * ((∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
        if c' + kk ∈ sizes n h c then B c' kk else 0) * leafFactor n (j + 1))
      ≤ w * ((∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
        if min 11 (c' + kk) = c.val + 3 then B c' kk else 0) * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul step hLF hLF0 A0) hw0
    _ ≤ T * ((∑ c' ∈ range 3, ∑ kk ∈ range (n + 1),
        if min 11 (c' + kk) = c.val + 3 then B c' kk else 0) * R) :=
        mul_le_mul_of_nonneg_right hwT (mul_nonneg A0 hR0)

#print axioms roleBill_le_review

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
