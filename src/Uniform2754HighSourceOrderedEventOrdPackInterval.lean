import Uniform2754HighSourceOrderedEventOrdPackFloor
import Uniform2754HighSourceOrderedEventOrdPackCensus

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw

theorem bracket (x d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
    ((x*t/d : ℕ) : ℚ) / t ≤ (x : ℚ)/d ∧
    (x : ℚ)/d ≤ (((x*t/d : ℕ) : ℚ)+1) / t := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have ht' : (0:ℚ) < t := by exact_mod_cast ht
  rw [div_le_div_iff₀ ht' hd',div_le_div_iff₀ hd' ht']
  constructor
  · exact_mod_cast Nat.div_mul_le_self (x*t) d
  have e : x*t < (x*t/d+1)*d := by
    rw [Nat.add_mul,one_mul]
    have hm := Nat.mod_lt (x*t) hd
    have he := Nat.mod_add_div (x*t) d
    rw [mul_comm d] at he
    omega
  exact_mod_cast e.le

variable (b m n bits counts book L scale R : ℕ)

theorem compress_eq :
    compress b m n bits counts book L scale R =
      vector R 17 (down b m n bits counts book L scale) := by
  rw [compress,acc_sum,vector]

theorem decompress (h : compress b m n bits counts book L scale 1 < R)
    (j : ℕ) (hj : j < 17) :
    compress b m n bits counts book L scale R / R^j % R =
      down b m n bits counts book L scale j := by
  rw [compress_eq] at h ⊢
  exact digit _ hj h

#print axioms decompress
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
