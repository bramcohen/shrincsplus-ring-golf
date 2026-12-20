import Uniform2754HighSourceOrderedEventOrdSourceJournalBound
import Uniform2754HighSourceOrderedEventOrdSourceFirst

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem consecutive_suffix {a t : ℕ} {ds : List (Fin 4)}
    (hs : consecutive a t ds) {d : Fin 4} {ts : List (Fin 4)} (h : d :: ts <:+ ds) :
    a + d.val + 1 + ts.length = t + ds.length := by
  obtain ⟨l,rfl⟩ := h
  induction l generalizing t with
  | nil =>
    simp only [List.nil_append,consecutive,List.length_cons] at hs ⊢
    omega
  | cons i l ih =>
    rw [List.cons_append,consecutive] at hs
    have hr := ih hs.2
    rw [List.cons_append,List.length_cons]
    omega

theorem journal_mean (R : Schedule) (hz : ∀ d, (R d).low = 0)
    {f : Value} (hf : Marker.Good f) (hc : Complementary f)
    (x : Res) (n : ℕ) (k : Fin 3) (r : Ticket) (a t : ℕ)
    (H : Ticket → Prop) (P A : Fin 4 → Ticket → Prop)
    (ds : List (Fin 4)) (hd : ds.Nodup) (hs : consecutive a t ds)
    (hp : ∀ d ∈ ds, probability (fun s => H s ∧ P d s) ≤ probability H * (R d).resolve)
    (ha : ∀ d ∈ ds, probability (fun s => H s ∧ A d s) ≤ probability H * (R d).arrive)
    (he : ∀ d ∈ ds, Exposed k (a+d.val+1) (fun s => H s ∧ A d s))
    (hu : t+ds.length ≤ 46)
    (ho : ∀ s, H s → ¬onS k r s t)
    (hg : ∀ s, H s → supports k r s a P A ds) :
    weight H (fun s => journal k r s f n t x ds) ≤
      probability H * roll R f ds .active x n := by
  have hl : ds.length ≤ 4 := by
    simpa using hd.length_le_card
  refine first_contact R hz hf hc x n k r a H P A ds hd hp ha he ?_ _ ?_
  · intro d ts ht
    exact (consecutive_suffix hs ht).trans_le hu
  exact fun s h => journal_bound k r s hf n a t x ds (by omega) P A (hg s h) hs (ho s h)

#print axioms journal_mean
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
