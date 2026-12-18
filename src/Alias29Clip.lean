import Alias29Allocation
namespace Short2755.Primary.RootGame.Alias29
noncomputable section
set_option maxHeartbeats 6000000
variable {m d x z : ℚ}

/-- The retained preguard mass, including the zero second moment. -/
def keep (m d x : ℚ) := if 2*d*x ≤ m then x else m/(2*d)
def quote (m d x : ℚ) := m * (x - keep m d x) + d * (keep m d x)^2

theorem spec (hm : 0 ≤ m) (_hd : 0 ≤ d) (hx : 0 ≤ x) :
    0 ≤ keep m d x ∧ keep m d x ≤ x ∧ 2*d*keep m d x ≤ m ∧
    (keep m d x = x ∨ 2*d*keep m d x = m) := by
  unfold keep
  split
  · exact ⟨hx,le_rfl,by assumption,Or.inl rfl⟩
  · rename_i h
    have hp : 0 < 2*d := by
      by_contra! e
      exact h ((mul_nonpos_of_nonpos_of_nonneg e hx).trans hm)
    have eq : 2*d*(m/(2*d)) = m := mul_div_cancel₀ _ hp.ne'
    exact ⟨div_nonneg hm hp.le, (div_le_iff₀ hp).mpr (by linarith),eq.le, Or.inr eq⟩

theorem supporting {t y : ℚ} (hd : 0 ≤ d) (ht : 2*d*t ≤ m) (hy : y ≤ z) :
    2*d*t*z - d*t^2 ≤ m*(z-y) + d*y^2 := by
  linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hy),
    mul_nonneg hd (sq_nonneg (t-y))]

theorem quoteEq (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    quote m d x = 2*d*keep m d x*x - d*(keep m d x)^2 := by
  unfold quote
  rcases (spec hm hd hx).2.2.2 with h|h
  · rw [h]; ring
  · linarith only [congrArg (fun a => a*(x-keep m d x)) h]

theorem quoteMin {y : ℚ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : y ≤ x) :
    quote m d x ≤ m*(x-y) + d*y^2 := by
  rw [quoteEq hm hd hx]
  exact supporting hd (spec hm hd hx).2.2.1 hy

theorem quoteLinear (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x) : quote m d x ≤ m*x := by
  simpa using quoteMin hm hd hx hx

theorem quoteGrid {a b l h : ℚ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1) (avg : x=a*l+b*h) :
    quote m d x ≤ a*quote m d l + b*quote m d h := by
  have hx : 0 ≤ x := by rw [avg]; positivity
  have ht := (spec hm hd hx).2.2.1
  have left := supporting hd ht (spec hm hd hl).2.1
  have right := supporting hd ht (spec hm hd hh).2.1
  rw [quoteEq hm hd hx]
  unfold quote
  linarith only [mul_le_mul_of_nonneg_left left ha,mul_le_mul_of_nonneg_left right hb,
    congrArg (fun w => w*d*(keep m d x)^2) one,
    congrArg (fun w => 2*d*keep m d x*w) avg]

theorem quoteMono {M D : ℚ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hm' : m ≤ M) (hd' : d ≤ D) : quote m d x ≤ quote M D x := by
  have h := (spec (hm.trans hm') (hd.trans hd') hx).2.1
  exact (quoteMin hm hd hx h).trans (add_le_add
    (mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr h))
    (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)))

theorem quoteScale {s : ℚ} (hm : 0 ≤ m) (_hd : 0 ≤ d) (_hx : 0 ≤ x) (hs : 0 < s) :
    quote m d (s*x) = s * quote m (s*d) x := by
  have h : keep m d (s*x) = s * keep m (s*d) x := by
    unfold keep
    rw [show 2*d*(s*x)=2*(s*d)*x by ring]
    split
    · rfl
    · rename_i he
      have hn : d ≠ 0 := by intro h; simp [h,hm] at he
      field_simp
  unfold quote
  rw [h]
  ring
#print axioms quoteGrid
#print axioms quoteScale
end
end Short2755.Primary.RootGame.Alias29
