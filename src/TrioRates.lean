import TrioLabels
namespace Short2755.Primary.Trio.Joint
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000

def first (j : ℕ) : ℚ :=
  if j < 14 ∨ 41 ≤ j then 1/3840 else
  if j < 17 then 121/(120*4096) else 961/(960*4096)

theorem intervals :
    (∀ j < 44, 7 ≤ j →
      (((16*2^j+2048)/2049 - (2^j)/2049 : ℕ) : ℚ)/(15*2*(2:ℚ)^j) ≤ first j) ∧
    (∀ j < 44, 9 ≤ j →
      (((2^j+2048)/2049 : ℕ) : ℚ)/(2*(2:ℚ)^j) ≤
        if j=9 then 1/1024 else if j=10 then 1/2048 else 1/4096) := by decide +kernel

theorem initialRate (t : Mark) (ha : 7 ≤ t.gap) (hb : t.gap < 44) :
    t.firstRate ≤ first t.gap := by
  unfold Mark.firstRate Mark.firstCap Mark.L
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact intervals.1 _ hb ha

theorem smallGap (δ L x y : ℤ)
    (hs : δ = 1 ∨ δ = -1 ∨ δ = 2 ∨ δ = -2)
    (hx : 0 ≤ x ∧ x < L) (hy : 0 ≤ y ∧ y < L)
    (hit : (δ*L+x-y)%2049 = 1024 ∨ (δ*L+x-y)%2049 = 1025) :
    256 < L ∧ (δ = 1 ∨ δ = -1 → 512 < L) := by
  rcases hs with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

theorem returnRate (t : Mark) (hb : t.gap < 44) (δ x y : ℤ)
    (hs : δ = 1 ∨ δ = -1 ∨ δ = 2 ∨ δ = -2)
    (hx : 0 ≤ x ∧ x < t.L) (hy : 0 ≤ y ∧ y < t.L)
    (hit : (δ*t.L+x-y)%2049 = 1024 ∨ (δ*t.L+x-y)%2049 = 1025) :
    9 ≤ t.gap ∧ (δ = 1 ∨ δ = -1 → 10 ≤ t.gap) ∧
    t.rate ≤ (if δ=1 ∨ δ = -1 then 1 else 2) *
      (if 11 ≤ t.gap then 1/4096 else 1/2048) := by
  have h := smallGap δ t.L x y hs hx hy hit
  have aux (n : ℕ) (h : (2:ℤ)^n < t.L) : n < t.gap := by
    by_contra! e
    unfold Mark.L at h
    rw [Nat.cast_pow,Nat.cast_ofNat] at h
    exact (not_lt.mpr (pow_le_pow_right₀ (by decide) e)) h
  have h9 : 9 ≤ t.gap := aux 8 h.1
  have h10 : δ=1 ∨ δ = -1 → 10 ≤ t.gap := fun he => aux 9 (h.2 he)
  refine ⟨h9,h10,?_⟩
  unfold Mark.rate Mark.cap Mark.L
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply (intervals.2 _ hb h9).trans
  split_ifs <;> first | norm_num | omega
  all_goals omega
#print axioms initialRate
#print axioms returnRate
end
end Short2755.Primary.Trio.Joint
