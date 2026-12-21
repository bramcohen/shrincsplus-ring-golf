import Uniform2754CarrierPathTarget
import Uniform2754CarrierWordShape

/-! Reconcile the menu word checks, the rank sum and the day-32 scale. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section

variable {n H k K j q : ℕ} {rs : List Ranked}

theorem raw_valid (shape : rs.all (shaped n k K) = true) {r : Ranked} (hr : r ∈ rs)
    {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a)
    {i : ℕ} (hi : i ≤ r.a) : (rawBlock r k i ws).valid := by
  obtain ⟨hk,_,_,ok⟩ := shaped_ok shape r hr
  obtain ⟨early,returns⟩ := ok ws hw
  unfold Block.valid Block.opened rawBlock
  simp only [Nat.add_sub_of_le hk]
  exact ⟨hi,early,returns,Nat.cast_nonneg _,Nat.cast_nonneg _⟩

theorem target_cap (shape : rs.all (shaped n k K) = true)
    (paid : Ranked.amount H j rs ≤ ((H.factorial * 256^H * q : ℕ) : ℚ)) :
    (rs.map (fixedMenu H k K j)).sum / (2:ℚ)^768 ≤ (q : ℚ) / (2:ℚ)^768 := by
  have ok (r : Ranked) (hr : r ∈ rs) : matchesTarget k K r := by
    obtain ⟨hk,hK,len,valid⟩ := shaped_ok shape r hr
    exact ⟨hk,hK,len,fun ws hw => (valid ws hw).1⟩
  rw [amount_target rs H k K j ok,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at paid
  have pos : (0 : ℚ) < H.factorial * 256^H :=
    mul_pos (by exact_mod_cast Nat.factorial_pos H) (pow_pos (by norm_num) _)
  exact div_le_div_of_nonneg_right (le_of_mul_le_mul_left paid pos) (by norm_num)

#print axioms raw_valid
#print axioms target_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
