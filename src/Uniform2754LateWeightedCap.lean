import Uniform2754LateWeightedExtension

/-! One discrete witness at each small state suffices, with the same
inactive-lane multiplier for the entire date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


namespace Stage
def capK (B : Stage) := B.atK (min B.k 5)
def slots (B : Stage) := B.r.lanes - (min B.k 5 + 2*B.p.toNat)

def Checked (B : Stage) (v e : ℚ) (i : ℕ) :=
  (Quad.reserve v e (B.capK.full B.slots)).Check B.slots i

variable {B : Stage} {r R v e : ℚ} {i : ℕ}

theorem Tail.reduce (h : B.Tail r R) (x : ℕ) :
    (B.full B.slots).eval (min x B.slots : ℕ) ≤
      R^(B.k-5) * (B.capK.full B.slots).eval (min x B.slots : ℕ) := by
  by_cases big : 5 ≤ B.k
  · unfold capK
    rw [min_eq_right big]
    exact h.full (min_le_right x _) big
  · unfold capK
    rw [min_eq_left (by omega : B.k ≤ 5),Nat.sub_eq_zero_of_le (by omega : B.k ≤ 5),
      pow_zero,one_mul]
    exact le_rfl

theorem Tail.pay (h : B.Tail r R) (hv : 0 ≤ v) (he : 0 ≤ e) (ck : B.Checked v e i)
    (x : ℕ) :
    B.D.L^x * (B.full B.slots).eval (min x B.slots : ℕ) ≤
      (B.D.L*(1+e))^x * (R^(B.k-5)*v) := by
  have hl : 0 ≤ B.D.L := zero_le_one.trans h.gd.l
  have pos := h.pos
  refine (mul_le_mul_of_nonneg_left (h.reduce x) (pow_nonneg hl _)).trans ?_
  rw [mul_left_comm,mul_left_comm ((B.D.L*(1+e))^x)]
  exact mul_le_mul_of_nonneg_left (Quad.capped _ hv he ck x hl) (pow_nonneg pos _)

#print axioms Tail.pay
end Stage
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
