import Uniform2754HighSourceOrderedEventOrdMarkerNonnegative
import Uniform2754HighSourceOrderedEventOrdMarkerChecked
import Uniform2754HighSourceOrderedEventOrdMarkerKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

abbrev Matrix := ℕ → Res → ℕ → ℚ

def Block.upperSum (B : Block) (p : Phase) (H : Matrix) (w : ℕ → ℚ) (c : ℕ) :=
  ∑ S, ∑ i ∈ range (B.rates.length+1), B.coeff (filterDays S p) i *
    ∑ j ∈ range 17, H c S j * w (min 16 (i+j))

variable (B U : Block) (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ)
  (q m : ℕ) (H : Matrix)

def Enclosure : Prop :=
  ∀ c ≤ 16, ∀ S j, j < 17 → kernel k b p fee q m c S j ≤ H c S j

theorem Block.enclosed (he : Enclosure k b p fee q m H)
    {w : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ w i) (c : ℕ) (hc : c ≤ 16) :
    B.weight (amount k b p fee q m c w) ≤ B.upperSum p H w c := by
  rw [Block.contract_eq]
  apply sum_le_sum
  intro S _
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (fee_nn _ _ _) (polynomial_nn _ _ _))
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (he c hc S j (mem_range.mp hj)) (hn _ (min_le_left _ _))

theorem Block.checked_upper (h : B.Match U) (hB : B.rates.length ≤ 8)
    (he : Enclosure k b p fee q m H) (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    {u v w : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) (hm : ∀ i < 16, v i ≤ v (i+1))
    (hv : ∀ i ≤ 16, v i ≤ w i) (hw : ∀ c ≤ 16, U.upperSum p H w c ≤ u c) :
    (B.row p fee).Checked k b q m u v := by
  apply B.checked U k b p fee q m u v w h hB hf hn hm hv
  intro c hc
  exact (U.enclosed k b p fee q m H he (w := w)
    (fun i hi => (hn i hi).trans (hv i hi)) c hc).trans (hw c hc)

#print axioms Block.checked_upper
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
