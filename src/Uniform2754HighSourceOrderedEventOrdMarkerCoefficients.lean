import Uniform2754HighSourceOrderedEventOrdMarkerMiss
import Uniform2754HighSourceOrderedEventOrdMarkerTarget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (k : Fin 3) (b : Fin 11) (p : Phase) (c r : ℕ)
  (fee : Fin 4 → ℚ) (v : ℕ → ℚ)

def coefficient (S : Res) (n : ℕ) :=
  targetMix (targetKey b) fun w =>
    winPay k (4*b.val) p (forcedMask p S) c r w w
      (fun j => v (min 16 (n+j))) * multiplier p (fun _ => false) fee S

theorem target_expand (t : Phase) (x : Res) (n : ℕ) :
    targetMix (targetKey b) (bookPay k (4*b.val) p c r (safe t x) fee v n) =
    ∑ S, basis (filterDays S t) (coefficient k b p c r fee v S) x n := by
  simp only [targetMix,bookPay,basis,coefficient,multiplier_basis,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro w _
  ring

#print axioms target_expand
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
