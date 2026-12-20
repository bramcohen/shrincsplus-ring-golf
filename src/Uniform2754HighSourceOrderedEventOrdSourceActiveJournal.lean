import Uniform2754HighSourceOrderedEventOrdSourceBranchStep
import Uniform2754HighSourceOrderedEventOrdSourceJournalGrade
import Uniform2754HighSourceOrderedEventOrdSourceAdmitted
import Uniform2754HighSourceOrderedEventOrdSourceSupport

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem active_journal (k : Fin 3) (r : Ticket) (H : Ticket → Prop)
    (R : Schedule) (hz : ∀ d, (R d).low = 0) {f : Value} (hf : Marker.Good f)
    (a n : ℕ) (x : Res) (t : ℕ) (ds : List (Fin 4)) (hl : ds.length ≤ 10)
    (ht : t+ds.length ≤ 46) (hc : consecutive a t ds)
    (hr : ∀ d ∈ ds, admits k r H (a+d.val) (R d))
    (K : Ticket → Prop) (hk : logEvent k r H K t) (he : Exposed k t H)
    (ho : ∀ s, K s → ¬onS k r s t) :
    VisitBound.weight K (fun s => journal k r s f n t x ds) ≤
      probability K * roll R f ds .active x n := by
  induction ds generalizing K t with
  | nil =>
    rw [←weight_const]
    apply avgMono
    intro s
    by_cases h : K s
    · simp [h,journal,roll,ho s h]
    simp [h]
  | cons d ds ih =>
    rw [List.length_cons] at hl ht
    rw [consecutive] at hc
    have h := hr d (by simp)
    rw [hc.1] at h
    obtain ⟨hm,hj⟩ := admitted h hk ho
    apply branch_step k r t K R hz hf d ds x n _ hm hj _
      (journal_join k r H K R hf t d ds (by omega) x n (by omega) hk he ho)
      (journal_resolve k r K R hz hf t d ds (by omega) x n ho)
    apply le_trans _ (ih (t+1) (by omega) (by omega) hc.2
      (fun i hi => hr i (List.mem_cons_of_mem d hi)) _
      (continue_log k r H K hk) (he.later (Nat.le_succ t)) (fun _ h => h.2))
    apply avgMono
    intro s
    by_cases hs : continuing k r K t s
    · rw [if_pos hs,if_pos hs]
      dsimp only
      rw [journal,if_neg (not_or.mpr ⟨ho s hs.1.1,hs.1.2⟩)]
    simp [hs]

#print axioms active_journal
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
