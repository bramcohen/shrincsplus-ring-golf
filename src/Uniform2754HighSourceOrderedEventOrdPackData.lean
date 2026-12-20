import Uniform2754HighSourceOrderedEventOrdPackCapacity
import Uniform2754HighSourceOrderedEventOrdPackFree

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res) (w : Days → ℕ)
  {W : ℕ} (hw : ∀ T, w T ≤ W)
  (m n B : ℕ) (h : (W * 2048^4)^(m+n) < B)

def data (hw : ∀ T, w T ≤ W) (m n B : ℕ) (h : (W * 2048^4)^(m+n) < B) : PairData where
  base := B
  m := m
  n := n
  x := rates k a p S 0 w 4 ∅ true
  y := rates k a p S 1 w 4 ∅ true - rates k a p S 0 w 4 ∅ true
  u := rates k a p S 0 w 4 ∅ false
  v := rates k a p S 1 w 4 ∅ false - rates k a p S 0 w 4 ∅ false
  D := W * 2048^4
  cap := by
    rw [Nat.add_sub_of_le (rates_mono k a p S w _ _ true),
      Nat.add_sub_of_le (rates_mono k a p S w _ _ false)]
    exact pair_cap k a p S w hw m n B h

theorem data_fits :
    Fits (data k a p S w hw m n B h) k a p S (fun T => (w T : ℚ) / W) := by
  have h0 (c : Bool) := rates_eq k a p S 0 w W 4 ∅ c
  have h1 (c : Bool) := rates_eq k a p S 1 w W 4 ∅ c
  simp only [Nat.cast_zero,Nat.cast_one] at h0 h1
  constructor <;> simp only [data,winFactor,h0,h1,Nat.cast_sub (rates_mono k a p S w 4 ∅ _),
    sub_div,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

#print axioms data_fits
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
