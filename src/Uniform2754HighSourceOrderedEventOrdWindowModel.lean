import Uniform2754HighSourceOrderedEventOrdWindowStep
import Uniform2754HighSourceOrderedEventOrdWindowPlain

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


/-- One price table for one template and target coordinate.
The marker window consists of blocks first through stop-1. -/
structure Replay where
  first : ℕ
  stop : ℕ
  rule : Fin 11 → Rule
  row : Fin 11 → WindowRow
  V : ℕ → ℕ → ℚ

namespace Replay
variable (T : Replay) (k : Fin 3) (q m : ℕ)

structure Checks : Prop where
  order : T.first ≤ T.stop
  end_le : T.stop ≤ 11
  prefixRows : rowChecks k q T.rule T.V 0 T.first
  middleRows : ∀ b : Fin 11, T.first ≤ b.val → b.val < T.stop →
    (T.row b).Checked k b q m (T.V b.val) (T.V (b.val+1))
  suffixRows : rowChecks k q T.rule T.V T.stop 11

def Pads : Prop :=
  ∀ b : Fin 11, T.first ≤ b.val → b.val < T.stop →
    (T.row b).Padding k b q m (T.V (b.val+1))

/-- The physical marker comparison receives a conditional bound at
the next boundary. It must account for the pinned marker histories
before using the free-helper block calculation. -/
def Markers (G : ℕ → Population q → ℚ) : Prop :=
  ∀ b : Fin 11, T.first ≤ b.val → b.val < T.stop →
    exitChecks k q T.V (b.val+1) (G (b.val+1)) →
    ∀ z : Population q, ∃ value : ℚ,
      weight (exitCell k b.val z) (G b.val) ≤ probability (exitCell k b.val z) * value ∧
      (T.row b).MarkerStep k b q m (T.V (b.val+1)) (clipped k (4*b.val) z) value

def Suffix (G : ℕ → Population q → ℚ) : Prop :=
  ∀ b : Fin 11, T.stop ≤ b.val → ∀ w,
    G b.val w = charge k b w (T.rule b) * G (b.val+1) w

theorem middle (h : T.Checks k q m) (hp : T.Pads k q m)
    (G : ℕ → Population q → ℚ) (hm : T.Markers k q m G)
    (b : Fin 11) (hl : T.first ≤ b.val) (hr : b.val < T.stop)
    (hg : exitChecks k q T.V (b.val+1) (G (b.val+1))) :
    exitChecks k q T.V b.val (G b.val) := by
  intro z
  obtain ⟨value,hz,hv⟩ := hm b hl hr hg z
  rw [weight_const]
  apply hz.trans
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  exact (T.row b).checked_marker k b q m (h.middleRows b hl hr) (hp b hl hr)
    (min_le_left _ _) hv

#print axioms middle
end Replay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
