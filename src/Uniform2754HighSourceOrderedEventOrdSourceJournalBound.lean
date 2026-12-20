import Uniform2754HighSourceOrderedEventOrdSourceSupport
import Uniform2754HighSourceOrderedEventOrdSourceJournalHere
import Uniform2754HighSourceOrderedEventOrdSourceJournalPaid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem journal_bound (k : Fin 3) (r s : Ticket) {f : Value} (hf : Marker.Good f)
    (n a t : ℕ) (x : Res) (ds : List (Fin 4)) (hl : ds.length ≤ 10)
    (P A : Fin 4 → Ticket → Prop) (hs : supports k r s a P A ds)
    (hc : consecutive a t ds) (ho : ¬onS k r s t) :
    journal k r s f n t x ds ≤
      f x n + impact f x n P A (carry r f x n a) s ds := by
  induction ds generalizing t with
  | nil => simp [journal,ho,impact]
  | cons d ds ih =>
    rw [List.length_cons] at hl
    rw [consecutive] at hc
    obtain ⟨rfl,hc⟩ := hc
    obtain ⟨hp,ha⟩ := hs d (by simp) ho
    obtain ⟨hn,hpay,hjoin⟩ := excess_parts r hf x n a P A s d ds
    have ht := impact_nn r hf n a x P A s ds
    rw [journal,impact,← add_assoc]
    by_cases hr : resolves k r s (a+d.val)
    · rw [if_pos (Or.inr hr),journal_paid k r s f n _ _ ds (by omega) ho hr]
      exact (sub_le_iff_le_add'.mp (hpay (hp hr))).trans (le_add_of_nonneg_right ht)
    rw [if_neg (not_or.mpr ⟨ho,hr⟩)]
    by_cases h : onS k r s (a+d.val+1)
    · rw [journal_here k r s f n _ x ds (by omega) h]
      exact (hjoin (ha h)).trans ((le_add_of_nonneg_left (hf.nn x n)).trans
        (le_add_of_nonneg_right ht))
    exact (ih (a+d.val+1) (by omega) (fun i hi => hs i (List.mem_cons_of_mem d hi))
      hc h).trans (add_le_add (le_add_of_nonneg_right hn) le_rfl)

#print axioms journal_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
