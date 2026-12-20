import Uniform2754LatePrefixPool

/-! At the recent-window boundary only busy lanes remain counted.
The other lanes that were ever used are covered by the stored group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n t : ℕ} {r : Row} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}

def entryPhase (r : Row) (t : ℕ) := if t ≤ r.start then 0 else r.start

structure Entry (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ) : Prop where
  lanes : r.lanes = n
  busy : s.busy = B.card
  count : s.count = (book (entryPhase r t) B d).card
  few : (staleSet (book (entryPhase r t) B d) d).card ≤ s.stale r
  time : ∀ i, d i ≤ t

theorem group_size (r : Row) (s : State) :
    min r.lanes (s.count - s.busy) ≤ (s.reset r r.start).stale r := by
  simp only [State.stale,State.reset,if_true]
  split <;> split <;> omega

theorem Entry.reset (h : Entry r t s B d) : Inventory r t (s.reset r t) B d := by
  by_cases e : t = r.start
  · subst t
    have eq : book (phase r r.start) B d = B := by
      ext i
      simp [mem_book,phase,not_lt.mpr (h.time i)]
    have old : s.count = (book 0 B d).card := by simpa [entryPhase] using h.count
    refine ⟨h.lanes,?_,?_,?_⟩
    · simpa [State.reset,State.busy] using h.busy
    · simp only [State.reset,if_true,eq,h.busy]
    · rw [eq]
      refine le_trans ?_ (group_size r s)
      rw [old,h.busy,h.lanes,←card_sdiff_of_subset (book_sub 0 B d)]
      apply le_min
      · simpa using (card_le_univ (staleSet B d))
      · apply card_le_card
        intro i hi
        obtain ⟨hb,hd⟩ := mem_filter.mp hi
        exact mem_sdiff.mpr ⟨mem_book.mpr (.inr hd),(mem_sdiff.mp hb).2⟩
  · have p : phase r t = entryPhase r t := by unfold phase entryPhase; split_ifs <;> omega
    rw [State.reset,if_neg e]
    exact ⟨h.lanes,h.busy,p.symm ▸ h.count,by rw [p]; exact h.few⟩

theorem phase_next (r : Row) (t : ℕ) : entryPhase r (t+1) = phase r t := by
  unfold entryPhase phase
  split_ifs <;> omega

#print axioms Entry.reset
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
