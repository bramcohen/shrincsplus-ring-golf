import Uniform2754IncompleteD1ParcelRound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit Below)
open _root_.Uniform2754.D1.Fresh (rowCeil)
set_option Elab.async false

theorem parcelBill {w k s B : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (phase : ℕ) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) (dest : State) (a : ℕ)
    (xs : List Parcel) (same : ∀ p ∈ xs, p.dest = dest ∧ p.active = a)
    (src : ∀ p ∈ xs, Below w B p.word)
    (room : parcelWeight xs * B + (2^s-1) < 2^(k+s)) :
    let ms := maskDict phase a
    (xs.map (Parcel.value phase w f)).sum ≤ (2:ℚ)^s *
      rowValue phase w f dest a (rowCeil w ms.length k s (parcelWord xs)) := by
  let ms := maskDict phase a
  let price := fun i => f (masked dest (ms.getD i {}))
  have eq (j : Fin xs.length) : Parcel.value phase w f (xs.get j) =
      ∑ i ∈ range ms.length,
        (↑((xs.get j).factor * digit w i (xs.get j).word) : ℚ) * price i := by
    obtain ⟨hd,ha⟩ := same _ (List.get_mem xs j)
    simp only [Parcel.value,hd,ha,rowValue,ms,price,mul_sum,Nat.cast_mul,mul_assoc]
  dsimp only [rowValue]
  rw [parcelSumGet,sum_congr rfl (fun j _ => eq j),sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←sum_mul,←Nat.cast_sum,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (nn _)
  have bound := parcelRound hw hk xs src room i (mem_range.mp hi)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.cast_le (α := ℚ)).mpr bound

#print axioms parcelBill
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
