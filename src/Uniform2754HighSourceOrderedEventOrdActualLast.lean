import Uniform2754HighSourceOrderedEventOrdActualLog
import Uniform2754HighSourceOrderedEventOrdActualMiss

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem latest {t : ℕ} (ho : ¬onS k x z t) :
    (¬onS k x z 0 ∧ quiet k x 0 t z) ∨
    ∃ r < t, ¬onS k x z (r+1) ∧ quiet k x (r+1) t z ∧
      (onS k x z r ∨ resolves k x z r) := by
  let S := (range t).filter fun r => onS k x z r ∨ resolves k x z r
  have after : ∀ a ≤ t, (∀ d ∈ S, d < a) → ¬onS k x z a ∧ quiet k x a t z := by
    intro a hu ha
    · have off : ∀ d, a ≤ d → d ≤ t → ¬onS k x z d := by
        intro d h hd
        rcases hd.eq_or_lt with e|e
        · exact e.symm ▸ ho
        exact fun b => (ha d (mem_filter.mpr ⟨mem_range.mpr e,Or.inl b⟩)).not_ge h
      exact ⟨off a le_rfl hu,fun d h hd =>
        ⟨fun b => (ha d (mem_filter.mpr ⟨mem_range.mpr hd,Or.inr b⟩)).not_ge h,
          off (d+1) (by omega) hd⟩⟩
  by_cases ne : S.Nonempty
  · let r := S.max' ne
    have hm : r ∈ S := S.max'_mem ne
    obtain ⟨hr,hb⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := after (r+1) (mem_range.mp hr) (fun d hd => Nat.lt_succ_of_le (le_max' S d hd))
    exact Or.inr ⟨r,mem_range.mp hr,h1,h2,hb⟩
  exact Or.inl (after 0 (Nat.zero_le _) (fun d h => (ne ⟨d,h⟩).elim))

theorem log_fresh (hr : ranksOnly H) {t : ℕ} (ht : t < 46)
    (ho : ¬onS k x z t) (h0 : ¬onS k x z 0) (hq : quiet k x 0 t z) :
    Charges k x (sameLog k x H z t) t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  apply fresh_rates k x H hr ht _ _ (fun _ h => h.1) (log_exposed k x H z hr ht.le)
    (log_off k x H z ho)
  intro y h
  apply extend_log k x H z _ _ hq
  · refine ⟨h.1,fun _ hd => (Nat.not_lt_zero _ hd).elim,?_⟩
    intro d hd
    have : d = 0 := by omega
    subst d
    exact iff_of_false h.2.1 h0
  exact fun d _ hd => pending_misses k x H h hd

#print axioms log_fresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
