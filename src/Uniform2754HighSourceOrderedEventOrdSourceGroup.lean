import Uniform2754HighSourceOrderedEventOrdSourceSchedule
import Uniform2754HighSourceOrderedEventOrdIntegerCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem groups_of_days {m : ℕ} (f u : Fin m → Marker.Schedule)
    (h : ∀ i d, (f i d).Encloses (u i d)) :
    Marker.Groups (List.ofFn f) (List.ofFn u) := by
  induction m with
  | zero => simp [Marker.Groups]
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ (fun i => h i.succ))

theorem grouped {m : ℕ} (c : Code.Clock) (a : Fin m → Code.Site)
    (v : Fin m → Fin 4 → ℕ) (hv : ∀ i, Targets c (a i) (v i))
    (u : Fin m → Days4 (2^48)) (hz : ∀ i d, (u i d).low = 0)
    (ha : ∀ i (d : Fin 4), c.rate d.val (a i) false ≤ (u i d).resolve)
    (hb : ∀ i (d : Fin 4), c.rate d.val (a i) true ≤ (u i d).arrive) :
    Marker.Groups (List.ofFn fun i => schedule c (a i) (v i))
      ((List.ofFn u).map (Markers.schedule (by decide))) := by
  rw [List.map_ofFn]
  apply groups_of_days
  exact fun i d => schedule_enclosed c _ _ (hv i) d _ (hz i d) (ha i d) (hb i d)

#print axioms grouped
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
