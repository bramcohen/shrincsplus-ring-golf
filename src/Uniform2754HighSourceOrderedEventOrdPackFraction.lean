import Uniform2754HighSourceOrderedEventOrdPackExtract
import Uniform2754HighSourceOrderedEventOrdPackNumerator
import Uniform2754HighSourceOrderedEventOrdPackReplay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
variable (k : Fin 3) (b : Fin 11) (phase : Phase) (S : Res)
  (h p s labels L book : ℕ)
  (hp : Profile k b phase (forcedMask phase S) (marked s) (rest h p s) (entry h))
  (hv : defects b.val h p s labels L book = 0)

include hp hv in
theorem exact_fraction (hl : 0 < L) (m n bits : ℕ)
    (fee : Fin 4 → ℚ) (hs : 15 ≤ m+n) (hB : poolBase b m n ≤ 2^bits)
    (j : ℕ) (hj : j ≤ 16) :
    Marker.free k b phase m n fee S j =
      (result bits (census labels L (Paths.radix b.val)) book L m n j : ℚ) /
        ((Paths.radix b.val : ℚ) * (den b : ℚ)^(m+n)) *
        multiplier phase (fun _ => false) fee S := by
  rw [free_fraction m n _ k b phase S fee hs hB j hj]
  simp only [result,extract,replay k b phase _ h p s labels L book hp hv hl,
    acc_sum,slice,Nat.shiftRight_eq_div_pow,pow_mul,rawBin,packedBin]

#print axioms exact_fraction
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
