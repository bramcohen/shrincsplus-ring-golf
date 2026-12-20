import Uniform2754HighSourceOrderedEventOrdBillPath

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
open Marker
variable {D : ℕ} (S : Res) (R : Days4 D) (r : ℕ)

theorem single_eq (a b : ℕ → ℕ) (hit : ℕ → Bool)
    (ha : ∀ d : Fin 4, a d.val = (R d).resolve)
    (hb : ∀ d : Fin 4, b d.val = (R d).arrive)
    (hz : ∀ d, (R d).low = 0) (hh : ∀ d : Fin 4, hit d.val = S d) :
    single D r a b hit = point S R 0 + point S R 1 * r := by
  have hm (d : Fin 4) :
      step D (a d.val) (b d.val) (hit d.val) =
        step D (R d).resolve (R d).arrive (S d) := by rw [ha,hb,hh]
  have h3 := linear_step S R r 3 [] (hz _) (linear_nil S R r)
  have h2 := linear_step S R r 2 [3] (hz _) h3
  have h1 := linear_step S R r 1 [2,3] (hz _) h2
  have h0 := linear_step S R r 0 [1,2,3] (hz _) h1 .active
  rw [←hm 0,←hm 1,←hm 2,←hm 3] at h0
  exact h0

#print axioms single_eq
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
