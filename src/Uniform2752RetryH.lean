import Uniform2754RetryFrames

/-! The exact retry table `H` (CHECKLIST section 3, completeness).

`H s r n k` is the bound on the chance that the loop is still unfinished after `n` further
attempts with `k` rejections left, when one attempt skips with weight `s` and retries with
weight `r`:

  `H 0 k = 1`,  `H n 0 = 1`,  `H (n+1) (k+1) = s * H n (k+1) + r * H n k`.

It replaces the closed form `chanceLeft n j = (1 - 1/131072)^n + (1/65536)^(26 - j)` of the 2,753
route by an equality, so the prefix-weight induction (`limitBy` / `exhaustBound`, weight `W`
constant under refresh) closes with `H` and the end bound is
`RetryBudget.frames_tail` at `2^25` attempts and `26` slots: `1/2^395`, with no claim on any fixed
table.  `H` itself has the fuel and the number of slots as arguments; only `tail` fixes them. -/
namespace Uniform2752.RetryH
set_option autoImplicit false

/-- The retry table. -/
def H (s r : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, k + 1 => s * H s r n (k + 1) + r * H s r n k

section
variable {s r : ℚ}

@[simp] theorem H_zero_left (k : ℕ) : H s r 0 k = 1 := rfl
@[simp] theorem H_zero_right (n : ℕ) : H s r n 0 = 1 := by cases n <;> rfl

theorem H_succ (n k : ℕ) : H s r (n + 1) (k + 1) = s * H s r n (k + 1) + r * H s r n k := rfl

theorem H_nonneg (hs : 0 ≤ s) (hr : 0 ≤ r) : ∀ n k, 0 ≤ H s r n k
  | 0, _ => by simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      rw [H_succ]
      exact add_nonneg (mul_nonneg hs (H_nonneg hs hr n (k + 1)))
        (mul_nonneg hr (H_nonneg hs hr n k))

/-- The table is a recurrence in the sense of `frames_tail` (with equality). -/
theorem H_recurrence (n k : ℕ) :
    H s r (n + 1) (k + 1) ≤ s * H s r n (k + 1) + r * H s r n k := (H_succ n k).le

end

/-- The end bound: `2^25` attempts, `26` slots, skip weight at most `1 - 1/120000`, retry weight at
most `1/10^10`: at most `1/2^395`. -/
theorem tail (s r : ℚ) (hs0 : 0 ≤ s) (hs : s ≤ 1 - 1/120000) (hr0 : 0 ≤ r)
    (hr : r ≤ 1/10^10) : H s r (2^25) 26 ≤ 1/2^395 :=
  Short2755.Primary.RootGame.RetryBudget.frames_tail (H s r) s r hs0 hs hr0 hr
    (fun k => by simp) (fun n => by simp) H_recurrence

#print axioms tail
end Uniform2752.RetryH
