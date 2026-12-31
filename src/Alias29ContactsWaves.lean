import Alias29ContactsTraceBound
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 9500
variable (k : Fin 3) {q : ℕ} (a : Bucket q)
def sizeFactor := (checkpoint k a 11).card *
     ((checkpoint k a 22).card * (checkpoint k a 33).card)
theorem waveRatio (m : ℕ) (hm : sizeFactor k a ≤ m) :
  avg (fun r => Masks.ind (Event.regular k a r)) ≤
  ((m:ℚ)/2^44) * ∑ s, lastAt k a s := by
 refine (waveSum k a).trans ?_
 simp only [admissible,atWave,sum_product,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,coreSize,
  Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 have p : 0 < (Event.width k:ℚ) := Nat.cast_pos.mpr (Event.limits k).1
 refine le_trans (b:=((sizeFactor k a:ℚ)/2^44) * ∑ s, lastAt k a s) ?_
  (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
    (sum_nonneg (fun s _ => lastPositive k a s)))
 unfold sizeFactor
 push_cast
 apply le_of_eq
 field_simp
end
end Short2755.Primary.RootGame.Alias29.Reentry
