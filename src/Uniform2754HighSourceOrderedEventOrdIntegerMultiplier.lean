import Uniform2754HighSourceOrderedEventOrdIntegerSides
import Uniform2754HighSourceOrderedEventOrdPackTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker

def factor (p : Phase) (fee : Fin 4 → ℚ) (q m c : ℕ) (S : Res) :=
  if 16 ≤ c then multiplier none (fun _ => false) fee S
  else Plan.factor ⟨p,(fun _ => false),fee,0,(fun _ => 0),q⟩ (freeSlots p q m c) *
    multiplier p (fun _ => false) fee S

theorem envelope_mul (x t : ℕ) (a b : ℚ) (h : 0 ≤ a) :
    a * Raw.envelope x t b = Raw.envelope x t (a*b) := by
  rw [Raw.envelope,Raw.envelope,mul_max_of_nonneg _ _ h,mul_left_comm a,mul_left_comm a]

theorem rounded_eq (p : Phase) (fee : Fin 4 → ℚ) (q m t R : ℕ) (words : Raw.Words)
    (c : ℕ) (S : Res) (j : ℕ) :
    Raw.rounded p fee q m t R words c S j =
      Raw.envelope (words c S / R^j % R) t (factor p fee q m c S) := by
  unfold Raw.rounded factor
  dsimp only
  split
  · rfl
  apply envelope_mul
  cases p <;> simp only [Plan.factor] <;> positivity

#print axioms rounded_eq
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
