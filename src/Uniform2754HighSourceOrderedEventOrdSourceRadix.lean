import Uniform2754HighSourceOrderedEventOrdSourceDecode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem term_one {k z : ℕ} (hk : k ≤ 10) (hz : z < 2049) (d : ℕ) :
    term d k z 1 1 ≤ 1024 := by
  have hn : 2^k ≤ 2049 := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (by decide)
  have hl : 2 ≤ 2^d + 1 := by
    have : 0 < 2^d := by positivity
    omega
  simp only [term,numerator,one_pow,mul_one,Nat.sub_add_cancel (edges_le hn hz hl)]
  rw [←overlap_card hn hz]
  calc
    _ ≤ 2^k * 2^(10-k) := Nat.mul_le_mul_right _
      ((card_filter_le _ _).trans_eq (card_range _))
    _ = 1024 := by rw [←pow_add,Nat.add_sub_of_le hk]; decide

theorem small {k t : ℕ} (hk : k+t ≤ 11) (d s : ℕ) :
    total d k s 1 1 t < 65536 := by
  unfold total
  have hv : ∀ i ∈ range t, term (d+i) (k+i) (offset s i) 1 1 ≤ 1024 := by
    intro i hi
    rw [mem_range] at hi
    exact term_one (by omega) (Nat.mod_lt _ (by decide)) _
  apply lt_of_le_of_lt (sum_le_sum hv)
  rw [sum_const,card_range,smul_eq_mul]
  omega

#print axioms small
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
