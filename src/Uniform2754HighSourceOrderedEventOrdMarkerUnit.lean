import Uniform2754HighSourceOrderedEventOrdMarkerPair
import Uniform2754HighSourceOrderedEventOrdMarkerCoefficients

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

theorem win_units (k : Fin 3) (a : ℕ) (p : Phase) (S : Res) (c r : ℕ)
    (w : Days → ℚ) (F : ℕ → ℚ) :
    winPay k a p S c r w w F =
      ∑ j ∈ range 17, winPay k a p S c r w w (single j) * F j := by
  let t := convEntry (winWeight k a p S w true c) (winWeight k a p S w false r)
  let z := winFactor k a p S w true 1 ^ c * winFactor k a p S w false 1 ^ r -
    ∑ j ∈ range 17, t j
  have he : ∀ j ∈ range 17, winPay k a p S c r w w (single j) * F j =
      t j * F j + (if 16 = j then z * F j else 0) := by
    intro j hj
    change ((∑ l ∈ range 17, t l * single j l) + z * single j 16) * F j = _
    simp [single,mul_ite,ite_mul,hj,add_mul]
  rw [sum_congr rfl he,sum_add_distrib,sum_ite_eq,if_pos (by decide : 16 ∈ range 17)]
  rfl

variable (k : Fin 3) (b : Fin 11) (p : Phase) (c r : ℕ)
  (fee : Fin 4 → ℚ) (S : Res)

def free (j : ℕ) :=
  targetMix (targetKey b) fun w =>
    winPay k (4*b.val) p (forcedMask p S) c r w w (single j) * multiplier p (fun _ => false) fee S

theorem coeff_units (v : ℕ → ℚ) (i : ℕ) :
    coefficient k b p c r fee v S i =
      ∑ j ∈ range 17, free k b p c r fee S j * v (min 16 (i+j)) := by
  unfold coefficient free targetMix
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [win_units,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

#print axioms coeff_units
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
