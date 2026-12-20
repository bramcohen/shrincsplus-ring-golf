import Uniform2754ChainWarmProofTraceShadowCharge
import Uniform2754ChainWarmProofTraceShadowVerifyY

namespace WarmCore.Intake.Shadow
open AgePoly
set_option exponentiation.threshold 2048

variable {σ : Type} {size : σ → ℕ} {x : σ}

/-- Stage two uses the single-source age head. Stages three through five
use the dense one. The only numerical checks are the two integer tests. -/
theorem late_step
    (cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)
    (hc : ∀ k i g c F G C, size (cell k i g c F G C) = k+i+g+c)
    (l i g F G : ℕ) (hx : size x = l+i+g) (hl : l ≤ 9) (hF : F ≤ min i 1)
    {k e : ℕ} (he : e ≤ 1) (hk : k+e ≤ l) (u : ℕ) (hu : l+i+g+u ≤ 28)
    (early : Bool) {a b : ℕ} (ha : 0 < a) (ha' : a ≤ 2048) (hb : b ≤ 2048)
    (hρ : 1 ≤ (b : ℚ)/a) (S : ℚ) (hS : 0 < S)
    (A : σ → ℕ → ℕ) (Y : Checkpoints) (D : Sheet) (y : ℕ)
    (hz : ∀ k i g F G, ¬ onPage k i g G → ∀ c C d, A (cell k i g c F G C) d = 0)
    (hs : ∀ k i g F G, onPage k i g G → F ≤ min i 1 →
      support (fun c C => cell k i g c F G C) A early)
    (hw : ∀ z d, A z d ≤ 2^440)
    (age : ∀ k i g F G U m, onPage k i g G → F ≤ min i 1 →
      k+i+g+U ≤ 28 → m ≤ min (9-k) U →
      packet (fun c C => cell k i g c F G C) A early a b U (min (9-k) U) (2^1024) /
        (2^1024)^m % (2^1024) ≤ (a^U * Nat.factorial 9) * Y k i g F G U m)
    (guard : feeWord (2^1280) l i g F G Y u D / (2^1280)^(2*l+1) < 2^1280)
    (test : feeWord (2^1280) l i g F G Y u D / (2^1280)^(2*k+e) % (2^1280) ≤ y * 2^500) :
    (transition cell hc 28 l i g F G hx hρ (slotRate l (armIndex l k e) D)
      (slotRate_nonneg _ _ _)).nextK 28 (fun z d => (A z d : ℚ)/S) u ≤ (y : ℚ)/S := by
  refine le_trans ?_ (checkFee (Nat.two_pow_pos 1280) he hk i g F G Y u D S hS y guard test)
  apply next_le_fees cell hc 28 l i g F G hx hl hF hρ _ _ _ u hu
  · intro k i g F G hp c C d
    simp [hz k i g F G hp c C d]
  · intro k i g F G U m hp hf hU hm
    exact checkY (fun c C => cell k i g c F G C) A early (B := 2^1024) le_rfl ha ha' hb
      hU le_rfl hm (by omega) S hS (Y k i g F G U m) (hs k i g F G hp hf)
      (fun c C d => hw _ _) (age k i g F G U m hp hf hU hm)

#print axioms late_step
end WarmCore.Intake.Shadow
