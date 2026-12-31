import Uniform2754PairedHigh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Batch Paths RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace HighRow
def Upper (k : Fin 3) (q a : ℕ) : Prop :=
 ∃ Q : Quotes (Fin q), Rows (Event.width k) Q ∧
   normalized (Event.width k) true Q ≤ a / (2:ℚ)^192
variable {q blast burst cut a : ℕ} {B : Pricing}
theorem byRoll (k : Fin 3) (h : Roll (Event.width k) q (2^192) blast burst cut B)
  (p : firstSum (Event.width k) q true (B 0 false) ≤ a * (Event.width k)^q) :
  Upper k q a := by
 have t := exactProof (H:=Fin q) (Event.width k)
 refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
  (h.scalar (widthOK k) (by positivity) true).trans ?_⟩
 have y : 0 < Event.width k := by
  have z := widthOK k
  rcases z with z|z|z <;> omega
 have e : starting (Event.width k) q true (bill (2^192) (B 0 false)) =
   (firstSum (Event.width k) q true (B 0 false):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
  simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
  apply sum_congr rfl
  intro l _
  ring
 rw [e]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw [div_le_iff₀ (by positivity)]
 exact_mod_cast p
theorem byTape (k : Fin 3) (D : ℕ)
  (h : Tape.result registered (Event.width k) q D true ≤ a * (Event.width k)^q) :
  Upper k q a := by
 apply byRoll k ((compact registered registered_ok _ q D (widthOK k)).roll (widthOK k))
 simp only [Tape.result,Tape.start,seriesAcc,chooseEq] at h
 exact h
#print axioms byTape
end HighRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
