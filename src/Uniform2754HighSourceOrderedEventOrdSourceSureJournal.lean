import Uniform2754HighSourceOrderedEventOrdSourceJournal
import Uniform2754HighSourceOrderedEventOrdSourceSupport
import Uniform2754HighSourceOrderedEventOrdSourcePadDays

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem sure_pay (R : Schedule) (hz : ∀ d, (R d).low = 0)
    {f : Value} (hf : Marker.Good f) (d : Fin 4) (ds : List (Fin 4))
    (hd : (R d).resolve = 1) (x : Res) (n : ℕ) :
    roll R f ds .active (paid d x) n ≤ roll R f (d::ds) .active x n := by
  rw [roll,tick,Rate.active,hd,hz]
  simp only [sub_self,zero_mul,zero_add,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (R d).arrive_nn ((roll_good R hf ds _).nn _ _))

theorem sure_journal (k : Fin 3) (r s : Ticket) (a : ℕ)
    (R : Schedule) (hz : ∀ d, (R d).low = 0) {f : Value} (hf : Marker.Good f)
    (n t : ℕ) (ds : List (Fin 4)) (hs : consecutive a t ds)
    (ho : ¬onS k r s (t+ds.length))
    (he : ∀ d ∈ ds, onS k r s (a+d.val) ∨ resolves k r s (a+d.val) → (R d).resolve = 1)
    (x : Res) :
    journal k r s f n t x ds ≤ roll R f ds .active x n := by
  induction ds generalizing t x with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at ho
    simp [journal,roll,ho]
  | cons d ds ih =>
    rw [consecutive] at hs
    rw [List.length_cons] at ho
    have h := ih (t+1) hs.2 (by rwa [show t+1+ds.length=t+(ds.length+1) by omega])
      (fun i hi => he i (List.mem_cons_of_mem d hi))
    rw [journal]
    split
    next hp =>
      apply (h _).trans
      apply sure_pay R hz hf
      apply he d (by simp)
      rwa [hs.1]
    exact (h _).trans (add_date R hz hf d ds x n)

#print axioms sure_journal
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
