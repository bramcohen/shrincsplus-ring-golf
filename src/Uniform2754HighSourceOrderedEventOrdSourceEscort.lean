import Uniform2754HighSourceOrderedEventOrdSourceImpact
import Uniform2754HighSourceOrderedEventOrdMarkerGood

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

def escort (r : Ticket) (f : Value) (n : ℕ) (s : Ticket) :
    ℕ → Res → List (Fin 4) → ℚ
  | _, x, [] => f x (n+1)
  | t, x, d :: ds =>
    (if Event.turn s t = Event.turn r t then escort r f n s (t+1) (paid d x) ds else 0) +
    (if Event.turn s t = !(Event.turn r t) then f (paid d x) n else 0)

theorem spent_bound (R : Schedule) {f : Value} (hf : Marker.Good f)
    (n : ℕ) (x : Res) (ds : List (Fin 4)) :
    f x n ≤ roll R f ds .spent x n := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [roll,tick]
    exact ih.trans (le_mul_of_one_le_left ((hf.nn x n).trans ih) (R d).scale_ge)

theorem ticket_half (k : Fin 3) {t : ℕ} (ht : t < 46)
    {H : Ticket → Prop} (he : Exposed k t H)
    (c : Bool) (F : Ticket → ℚ) (a b v : ℚ)
    (ha : weight (fun s => H s ∧ Event.turn s t = c) F ≤
      probability (fun s => H s ∧ Event.turn s t = c) * a)
    (hv : (a+b)/2 ≤ v) :
    weight H (fun s => (if Event.turn s t = c then F s else 0) +
      (if Event.turn s t = !c then b else 0)) ≤ probability H * v := by
  have branch (u : Bool) (G : Ticket → ℚ) :
      weight H (fun s => if Event.turn s t = u then G s else 0) =
        weight (fun s => H s ∧ Event.turn s t = u) G := by
    unfold weight
    apply congrArg avg
    funext s
    by_cases h : H s <;> simp [h]
  rw [weight_add,branch,branch,weight_const]
  apply le_trans (add_le_add ha le_rfl)
  rw [turnExact he ht,turnExact he ht]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (probNN H))
  exact le_of_eq (by ring)

#print axioms spent_bound
#print axioms ticket_half
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
