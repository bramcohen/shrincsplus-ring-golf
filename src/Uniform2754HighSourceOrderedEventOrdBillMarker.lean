import Uniform2754HighSourceOrderedEventOrdBillChain
import Uniform2754HighSourceOrderedEventOrdIntegerVector

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill

theorem marker_eq {D m : ℕ} (S : Res) (r : ℕ)
    (rs : Fin m → Days4 D) (u : Miss D)
    (a b : ℕ → ℕ → ℕ) (miss : ℕ → ℕ) (hit : ℕ → Bool)
    (ha : ∀ i : Fin m, ∀ d : Fin 4, a i.val d.val = (rs i d).resolve)
    (hb : ∀ i : Fin m, ∀ d : Fin 4, b i.val d.val = (rs i d).arrive)
    (hz : ∀ i d, (rs i d).low = 0)
    (hm : ∀ d : Fin 4, miss d.val = u.num d)
    (hh : ∀ d : Fin 4, hit d.val = S d) :
    marker D m r a b miss hit = u.units S [0,1,2,3] * markerWord S r (List.ofFn rs) := by
  have he (d : Fin 4) :
      (if hit d.val then miss d.val else D) = (if S d then u.num d else D) := by
    rw [hh,hm]
  unfold marker
  rw [chain_eq S r rs a b hit ha hb hz hh]
  simp only [Miss.units,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [←he 0,←he 1,←he 2,←he 3]
  rfl

#print axioms marker_eq
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
