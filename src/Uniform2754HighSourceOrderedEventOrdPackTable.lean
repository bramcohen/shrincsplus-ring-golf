import Uniform2754HighSourceOrderedEventOrdPackCertificate
import Uniform2754HighSourceOrderedEventOrdMarkerKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
open Marker

abbrev Words := ℕ → Res → ℕ

def Available (k : Fin 3) (b : Fin 11) (p : Phase) (q m scale R : ℕ) (words : Words) :=
  ∀ c ≤ 16, ∀ S, if 16 ≤ c then Ready k b none S q 0 scale R (words c S)
    else Ready k b p S c (freeSlots p q m c - c) scale R (words c S)

def rounded (p : Phase) (fee : Fin 4 → ℚ) (q m scale R : ℕ) (words : Words)
    (c : ℕ) (S : Res) (j : ℕ) :=
  let x := words c S / R^j % R
  if 16 ≤ c then envelope x scale (multiplier none (fun _ => false) fee S)
  else Plan.factor ⟨p,(fun _ => false),fee,0,(fun _ => 0),q⟩ (freeSlots p q m c) *
    envelope x scale (multiplier p (fun _ => false) fee S)

theorem Available.bound {k : Fin 3} {b : Fin 11} {p : Phase} {q m scale R : ℕ} {words : Words}
    (h : Available k b p q m scale R words) (hq : 29 ≤ q) (hm : m ≤ 8) (ht : 0 < scale)
    (fee : Fin 4 → ℚ) (c : ℕ) (hc : c ≤ 16) (S : Res) (j : ℕ) (hj : j ≤ 16) :
    Marker.kernel k b p fee q m c S j ≤ rounded p fee q m scale R words c S j := by
  have hr := h c hc S
  unfold Marker.kernel rounded
  dsimp only
  by_cases ho : 16 ≤ c
  · rw [if_pos ho] at hr
    rw [if_pos ho,if_pos ho]
    exact hr.bound (by omega) ht fee j hj
  rw [if_neg ho] at hr
  rw [if_neg ho,if_neg ho]
  apply mul_le_mul_of_nonneg_left
  · exact hr.bound (by unfold freeSlots; split <;> omega) ht fee j hj
  cases p <;> simp only [Plan.factor] <;> positivity

#print axioms Available.bound
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
