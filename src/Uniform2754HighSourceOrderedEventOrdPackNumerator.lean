import Uniform2754HighSourceOrderedEventOrdPackRemainder
import Uniform2754HighSourceOrderedEventOrdPackRadix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable {α : Type} [Fintype α] (P : α → PairData) (m n D B : ℕ)

theorem numerator (h : Uniform P m n D B) (hs : 15 ≤ m+n) (j : ℕ) (hj : j ≤ 16) :
    pooled P m n D B (Marker.single j) =
      (rawBin (key ∘ P) m n B j : ℚ) / (D : ℚ)^(m+n) := by
  rcases lt_or_eq_of_le hj with hj|hj
  · have he : 16 ≠ j := by omega
    simp [pooled,Marker.single,rawBin,hj,he]
  subst j
  rw [rawBin_last _ _ _ _ hs h.bound]
  simp [pooled,Marker.single]

theorem free_fraction (k : Fin 3) (b : Fin 11) (p : Phase) (S : Res)
    (fee : Fin 4 → ℚ) (hs : 15 ≤ m+n) (hB : poolBase b m n ≤ B) (j : ℕ) (hj : j ≤ 16) :
    Marker.free k b p m n fee S j =
      (rawBin (key ∘ rowData k b p (forcedMask p S) m n) m n B j : ℚ) /
        ((Paths.radix b.val : ℚ) * (den b : ℚ)^(m+n)) *
        multiplier p (fun _ => false) fee S := by
  rw [←packed_free_eq k b p S m n B hB hs,packedFree,
    numerator _ m n _ B (common_at k b p _ m n B hB) hs j hj]
  simp only [WordIndex,Fintype.card_fin,div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms free_fraction
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
