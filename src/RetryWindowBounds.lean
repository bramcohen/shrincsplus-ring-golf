import Uniform2752RetryH

/-! §3.2. Two-sided bounds on the exact retry table. These are
statements about the table, usable after a prefix-weighted estimate.
No probability bound at a fixed outside hash is assumed. -/

namespace Uniform2752.RetryH
set_option autoImplicit false
variable {s r S R d : ℚ}

theorem monotone (hs : 0 ≤ s) (hr : 0 ≤ r) (a : s ≤ S) (b : r ≤ R) (n k : ℕ) :
    H s r n k ≤ H S R n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [H_succ,H_succ]
      exact add_le_add (mul_le_mul a (ih _) (H_nonneg hs hr _ _) (hs.trans a))
        (mul_le_mul b (ih _) (H_nonneg hs hr _ _) (hr.trans b))

/-- Choose d by the exact identity s*d + r = d. For s < 1 this is
the ratio r/(1-s). Either exit alone supplies a lower bound. -/
theorem sandwich (hs : 0 ≤ s) (hr : 0 ≤ r) (small : s+r ≤ 1)
    (hd : 0 ≤ d) (le : d ≤ 1) (step : s*d + r = d) (n k : ℕ) :
    (s+r)^n ≤ H s r n k ∧ d^k ≤ H s r n k ∧ H s r n k ≤ (s+r)^n + d^k := by
  have nonneg := add_nonneg hs hr
  induction n generalizing k with
  | zero =>
    rw [H_zero_left,pow_zero]
    exact ⟨le_rfl,pow_le_one₀ hd le,le_add_of_nonneg_right (pow_nonneg hd _)⟩
  | succ n ih =>
    cases k with
    | zero =>
      rw [H_zero_right,pow_zero]
      exact ⟨pow_le_one₀ nonneg small,le_rfl,le_add_of_nonneg_left (pow_nonneg nonneg _)⟩
    | succ k =>
      have ratio : s * d^(k+1) + r * d^k = d^(k+1) := by
        rw [pow_succ',← mul_assoc,← add_mul,step]
      obtain ⟨a,b,c⟩ := ih (k+1)
      obtain ⟨u,v,w⟩ := ih k
      rw [H_succ]
      refine ⟨?_,?_,?_⟩
      · rw [pow_succ',add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left a hs) (mul_le_mul_of_nonneg_left u hr)
      · exact ratio.ge.trans (add_le_add (mul_le_mul_of_nonneg_left b hs)
          (mul_le_mul_of_nonneg_left v hr))
      · refine (add_le_add (mul_le_mul_of_nonneg_left c hs)
          (mul_le_mul_of_nonneg_left w hr)).trans_eq ?_
        rw [mul_add,mul_add,add_add_add_comm,← add_mul,ratio,pow_succ' (s+r)]

/-- One comparison at each adjacent pair of thresholds suffices.
N is the number of fuel units. Each unit contains B attempts. -/
theorem window (hs : 0 ≤ s) (hr : 0 ≤ r) (small : s+r ≤ 1)
    (hd : 0 ≤ d) (le : d ≤ 1) (step : s*d + r = d)
    {B N K : ℕ} {lo hi target : ℚ} (pos : 0 ≤ lo)
    (lower : lo ≤ (s+r)^B) (upper : (s+r)^B ≤ hi)
    (fuel : target < lo^N) (slots : target < d^K)
    (both : hi^(N+1) + d^(K+1) ≤ target) (u k : ℕ) :
    H s r (B*u) k ≤ target ↔ N+1 ≤ u ∧ K+1 ≤ k := by
  obtain ⟨a,b,c⟩ := sandwich hs hr small hd le step (B*u) k
  constructor
  · intro fit
    constructor
    · by_contra short
      have less : (s+r)^(B*N) ≤ (s+r)^(B*u) :=
        pow_le_pow_of_le_one (add_nonneg hs hr) small (Nat.mul_le_mul_left B (by omega))
      rw [pow_mul] at less
      exact (not_le_of_gt fuel) ((pow_le_pow_left₀ pos lower N).trans (less.trans (a.trans fit)))
    · by_contra short
      exact (not_le_of_gt slots) ((pow_le_pow_of_le_one hd le (by omega)).trans (b.trans fit))
  · rintro ⟨f,g⟩
    refine c.trans (le_trans (add_le_add ?_ (pow_le_pow_of_le_one hd le g)) both)
    refine (pow_le_pow_of_le_one (add_nonneg hs hr) small (Nat.mul_le_mul_left B f)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (add_nonneg hs hr) _) upper _

#print axioms monotone
#print axioms sandwich
#print axioms window
end Uniform2752.RetryH
