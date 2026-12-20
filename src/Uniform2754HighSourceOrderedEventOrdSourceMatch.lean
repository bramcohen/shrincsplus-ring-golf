import Uniform2754HighSourceOrderedEventOrdSourceAlign
import Uniform2754HighSourceOrderedEventOrdSourceFees
import Uniform2754HighSourceOrderedEventOrdIntegerVector
import Uniform2754HighSourceOrderedEventOrdMarkerChecked

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def window (c : Code.Clock) (a : ℕ → Code.Site) (v : ℕ → Fin 4 → ℕ)
    (m depth : ℕ) : Marker.Block where
  rates := List.ofFn fun i : Fin m => schedule c (a i.val) (v i.val)
  fees := fees c a v m depth

theorem matched {charges : ℕ} (plans : Code.Plans charges)
    (ha : Code.Plans.Audited plans) (c : Code.Clock)
    (a : ℕ → Code.Site) (v : ℕ → Fin 4 → ℕ) (m depth : ℕ)
    (hs : ∀ i < m, Admissible (a i)) (hv : ∀ i < m, Targets c (a i) (v i))
    (hj : ∀ d < 4, c.column d < 26)
    (hc : ∀ d < 4, chargeTest (chargeQ c d) (Code.field charges 96 (c.column d)))
    (e : Equiv.Perm (Fin m)) (u : Fin m → Days4 (2^48)) (w : Miss (2^48))
    (hz : ∀ i d, (u i d).low = 0)
    (hr : ∀ i (d : Fin 4), c.rate d.val (a (e i).val) false ≤ (u i d).resolve)
    (hb : ∀ i (d : Fin 4), c.rate d.val (a (e i).val) true ≤ (u i d).arrive)
    (hw : ∀ d : Fin 4, w.num d ≤ c.unpaid plans a m d.val) :
    (window c a v m depth).Match (block w (List.ofFn u) (by decide)) := by
  constructor
  · refine ⟨_,reorder (fun i : Fin m => schedule c (a i.val) (v i.val)) e,?_⟩
    exact grouped c (fun i => a (e i).val) (fun i => v (e i).val)
      (fun i => hv _ (e i).isLt) u hz hr hb
  intro d
  apply le_trans _ (clock_miss plans ha c a v m depth d hs
    (fun i hi => hv i hi d) (hj _ d.isLt) (hc _ d.isLt))
  change (w.num d : ℚ) / ((2^48:ℕ):ℚ) ≤ _
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hw d)) (by positivity)

#print axioms matched
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
