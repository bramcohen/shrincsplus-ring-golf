import Uniform2754HighSourceOrderedEventOrdSourceSeries
import Uniform2754HighSourceOrderedEventOrdPackDigit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def coeffAt (d k z j : ℕ) :=
  let n := 2^k
  let l := 2^d+1
  let e := edges n z l
  let m := overlap n z l - e
  ((if j = d then m else 0) + (if j = d+1 then e else 0)) * 2^(10-k)

def coefficients (d k s t j : ℕ) :=
  ∑ i ∈ range t, coeffAt (d+i) (k+i) (offset s i) j

theorem coeffAt_sum {d : ℕ} (hd : d < 18) (k z : ℕ) (w : ℕ → ℕ) :
    ∑ j ∈ range 19, coeffAt d k z j * w j =
      ((overlap (2^k) z (2^d+1) - edges (2^k) z (2^d+1)) * w d +
       edges (2^k) z (2^d+1) * w (d+1)) * 2^(10-k) := by
  simp only [coeffAt,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_range,
    if_pos (show d < 19 by omega),if_pos (show d+1 < 19 by omega)]
  ring

theorem coeffAt_term {d : ℕ} (hd : d < 18) (k z c F : ℕ) :
    ∑ j ∈ range 19, coeffAt d k z j * (c^j * F^(18-j)) = term d k z c F := by
  rw [coeffAt_sum hd k z (fun j => c^j * F^(18-j))]
  unfold term numerator
  rw [show 18-d = 18-(d+1)+1 by omega,pow_succ F]
  ring

#print axioms coeffAt_term
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
