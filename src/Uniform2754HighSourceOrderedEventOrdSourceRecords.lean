import Uniform2754HighSourceOrderedEventOrdSourceJournal
import Uniform2754HighSourceOrderedEventOrdSourceDropDates
import Uniform2754HighSourceOrderedEventOrdBellmanTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem records (k : Fin 3) (r s : Ticket) (f : Value) (a t : ℕ) (ds : List (Fin 4))
    (hc : consecutive a t ds) (x : Res) (n : ℕ) :
    ∃ y : Res, x ≤ y ∧ (∀ i ∈ ds, resolves k r s (a+i.val) → y i = true) ∧
      journal k r s f n t x ds =
        f y (if onS k r s (t+ds.length) then n+1 else n) := by
  induction ds generalizing t x with
  | nil =>
    refine ⟨x,le_rfl,by simp,?_⟩
    by_cases h : onS k r s t <;> simp [journal,h]
  | cons d ds ih =>
    rw [consecutive] at hc
    let z := if onS k r s t ∨ resolves k r s t then paid d x else x
    obtain ⟨y,hy,hr,he⟩ := ih (t+1) hc.2 z
    have hx : x ≤ z := by unfold z; split; exact pay_le d x; exact le_rfl
    refine ⟨y,hx.trans hy,?_,?_⟩
    · intro i hi hm
      rcases List.mem_cons.mp hi with h|h
      · subst i
        rw [hc.1] at hm
        have hb := hy d
        exact le_antisymm (by cases y d <;> decide) (by simpa [z,hm,paid] using hb)
      exact hr i h hm
    rw [journal,List.length_cons,show t+(ds.length+1) = t+1+ds.length by omega]
    exact he

theorem recorded_board (k : Fin 3) (r s : Ticket) {f : Value} (hf : Marker.Good f)
    (a : ℕ) (x : Res) (n : ℕ) :
    f (x ⊔ board k r a 4 s) (if onS k r s (a+4) then n+1 else n) ≤
      journal k r s f n a x [0,1,2,3] := by
  obtain ⟨y,hy,hr,he⟩ := records k r s f a a _ (block_days a) x n
  rw [he]
  apply hf.mono (sup_le hy _) _
  intro i
  have hi : i ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases i <;> decide
  by_cases hm : resolves k r s (a+i.val)
  · simp [hr i hi hm]
  simp [board,hist,hm]

#print axioms recorded_board
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
