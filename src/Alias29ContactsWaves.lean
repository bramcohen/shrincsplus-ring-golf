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

def wavePrice (q m : ℕ) := ((m:ℚ) / 2^44) * (2049 * guardOnly q)
theorem waveAverage (m : ℕ) (hm : ∀ a : Bucket q, sizeFactor k a ≤ m) :
    avg (External.regular k q) ≤ Load.unitCap k * wavePrice q m := by
  have u := avgMono (fun a : Bucket q => waveRatio k a m (hm a))
  rw [avgTimes,avgSeries] at u
  have l : (∑ s, avg (fun a : Bucket q => lastAt k a s)) ≤ 2049 * guardOnly q := by
    refine (sum_le_sum (s:=univ) (fun s _ => lastUpper k q s)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
  have j := u.trans (mul_le_mul_of_nonneg_left l (by positivity))
  exact (avgTimes (Load.unitCap k) (fun a : Bucket q =>
    avg (fun r => Masks.ind (Event.regular k a r)))).le.trans
    (mul_le_mul_of_nonneg_left j (Load.capPos k))
#print axioms waveAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
