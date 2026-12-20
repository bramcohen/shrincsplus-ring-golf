import Uniform2754HighSourceOrderedEventOrdPackDigit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable {N L : ℕ} (slots : Fin N → Fin L)

def frequency (j : ℕ) := (univ.filter (fun i => (slots i).val = j)).card

theorem frequency_sum (f : ℕ → ℕ) :
    (∑ j ∈ range L, frequency slots j * f j) = ∑ i, f (slots i) := by
  have h : ∀ i ∈ (univ : Finset (Fin N)), (slots i).val ∈ range L :=
    fun i _ => mem_range.mpr (slots i).isLt
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro j _
  rw [frequency,←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

def histogram (B : ℕ) := ∑ i, B^(slots i).val

theorem histogram_read (B : ℕ) (h : N < B) (j : ℕ) (hj : j < L) :
    histogram slots B / B^j % B = frequency slots j := by
  have hv (b : ℕ) : vector b L (frequency slots) = histogram slots b :=
    frequency_sum slots (fun i => b^i)
  rw [←hv]
  apply digit _ hj
  rw [hv]
  simpa [histogram] using h

#print axioms histogram_read
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
