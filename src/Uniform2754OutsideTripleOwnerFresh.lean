import Uniform2754OutsideTripleOwnerSingle
import Uniform2754OutsideTripleInteriorMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Function Window Window.Owner
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {n t b : ℕ} {k : Fin 3} {r : Ticket} {L : List (Mark n)}

theorem freshLocal {W : Bucket n → ℚ} (nnW : ∀ a,0 ≤ W a) (hb : b≤1) (ht : t≤26)
    (i : Fin n) (ok : ∀ a, W a ≠ 0 → At k t r (0,b) (a i) →
      ∀ d x y, fixed k (t+10+b) x y → W (update d i x) = W (update d i y)) :
    Repair.Local k t r W i (0,b) (1/(511+512*(b:ℚ))) := by
  intro a
  have nn (x : Ticket) : 0 ≤ W (update a i x) := nnW _
  by_cases can : ∃ x, At k t r (0,b) x ∧ W (update a i x) ≠ 0
  · obtain ⟨x,hx,h⟩ := can
    have spec := ok (update a i x) h (by simpa only [update_self] using hx)
    have pos : 0 < Event.width k*2^(t+10+b)/2049 := by
      have lo : 16 ≤ Event.width k := by fin_cases k <;> decide +kernel
      have u := Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide : 0<2) (show 10 ≤ t+10+b by omega))
      exact lt_of_lt_of_le (by decide : 0 < 16*2^10/2049) (Nat.div_le_div_right u)
    refine (Window.Owner.charge (At k t r (0,b)) (fixed k (t+10+b)) _ nn
      (spec a) pos (count k (by omega)) (upperSingle hb k r)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => nn x)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr pos) (by positivity),one_mul]
    exact_mod_cast arith k ⟨t,by omega⟩ ⟨b,by omega⟩ hx.2.1
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg (by positivity) (sum_nonneg fun x _ => nn x))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun h => can ⟨x,hx,h⟩ : W (update a i x) = 0).le
  exact le_rfl

#print axioms freshLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
