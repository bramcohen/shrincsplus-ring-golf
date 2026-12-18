import Alias29ColumnPosted
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
variable {S : Type} [Fintype S] (μ : Law S) (x : ℚ)

structure Frame (S : Type) where
  alarm : S → ℚ
  surv : S → ℚ
  interval : ∀ i, 0 ≤ surv i ∧ surv i ≤ 1

/-- Average the hidden-guess increment unconditionally, while the fresh match
and public strike estimates are weighted by the previous survival. -/
structure Step (p r : Frame S) where
  g : S → ℚ
  h : S → ℚ
  hidden : ∀ i, g i ≤ floorQ
  total : ∀ i, g i + h i ≤ x
  guesses : μ.ev r.alarm - μ.ev p.alarm ≤ μ.ev g
  outputs : μ.ev p.surv - μ.ev r.surv ≤ μ.ev (fun i => p.surv i * h i)

def value (p : Frame S) (j : ℕ) :=
  μ.ev p.alarm + floorQ*j + (1 - (1-(x-floorQ))^j * μ.ev p.surv)

variable {μ x} {p r : Frame S}
theorem Step.decrease (a : Step μ x p r) (lo : floorQ ≤ x) (hi : x ≤ 1) (j : ℕ) :
    value μ x r j ≤ value μ x p (j+1) := by
  let d := (1-(x-floorQ))^j
  have pos : 0 ≤ floorQ := by decide +kernel
  have nn : 0 ≤ d := pow_nonneg (by linarith) _
  have hd : d ≤ 1 := pow_le_one₀ (by linarith : 0 ≤ 1-(x-floorQ)) (by linarith)
  have fee : μ.ev a.g + d * μ.ev (fun i => p.surv i * a.h i) ≤
      floorQ + ((x-floorQ)*d)*μ.ev p.surv := by
    rw [←RootGame.mul,←RootGame.add,←RootGame.mul μ ((x-floorQ)*d),
        ←RootGame.const μ floorQ,←RootGame.add]
    apply RootGame.mono
    intro i
    have z := mul_nonneg nn (p.interval i).1
    have hz := mul_le_one₀ hd (p.interval i).1 (p.interval i).2
    rw [RootGame.const]
    linear_combination (1-d*p.surv i) * a.hidden i + (d*p.surv i) * a.total i
  have t := (add_le_add a.guesses (mul_le_mul_of_nonneg_left a.outputs nn)).trans fee
  unfold value
  rw [pow_succ,Nat.cast_add,Nat.cast_one]
  unfold d at t
  linarith only [t]

variable {q : ℕ}
structure History (μ : Law S) (x : ℚ) (q : ℕ) where
  frame : ℕ → Frame S
  initial : μ.ev (frame 0).alarm = 0
  clean : μ.ev (frame 0).surv = 1
  step : ∀ i < q, Step μ x (frame i) (frame (i+1))

theorem History.telescoped (h : History μ x q) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    μ.ev (h.frame q).alarm + (1-μ.ev (h.frame q).surv) ≤ cost x q := by
  have aux (i j : ℕ) (e : i+j=q) : value μ x (h.frame i) j ≤ cost x q := by
    induction i generalizing j with
    | zero =>
      have : j = q := by omega
      simp only [value,h.initial,h.clean,zero_add,mul_one,this,cost,le_refl]
    | succ i ih =>
      exact ((h.step i (by omega)).decrease lo hi j).trans (ih _ (by omega))
  simpa only [value,Nat.cast_zero,mul_zero,add_zero,pow_zero,one_mul] using aux q 0 rfl

theorem History.pay (h : History μ x q) (lo : floorQ ≤ x) (hi : x ≤ 1)
    (reward : S → ℚ) (comparison : ∀ i, reward i ≤
      (h.frame q).alarm i + (1-(h.frame q).surv i)) :
    μ.ev reward ≤ cost x q := by
  have z := RootGame.mono μ comparison
  rw [RootGame.add,RootGame.sub,RootGame.const] at z
  exact z.trans (h.telescoped lo hi)
#print axioms History.pay
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
