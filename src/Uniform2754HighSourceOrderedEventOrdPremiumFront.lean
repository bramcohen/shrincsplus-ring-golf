import Uniform2754HighSourceOrderedEventOrdPremiumHits

/-! Read the success event one date at a time. A parent that supplies
two children removes both from the next frontier. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (roots : ℕ → Finset Site)

def required (t : ℕ) (Y : Finset Site) (b : Bucket q) : Prop :=
  (∀ y ∈ Y, Joined (Event.tapes k b) (46-t) t y) ∧
  ∀ s, t ≤ s → s ≤ 46 → ∀ z ∈ roots s, Joined (Event.tapes k b) (46-s) s z

theorem required_next (t : ℕ) (ht : t < 46) (Y : Finset Site) (b : Bucket q) :
    required k roots t Y b ↔
    required k roots (t+1) (outstanding (Y ∪ roots t)
      (fun i => supplied k t (Y ∪ roots t) (b i))) b := by
  unfold required
  rw [← joined_step, ← show 46-t = 46-(t+1)+1 by omega]
  constructor
  · rintro ⟨hy,hf⟩
    exact ⟨fun z hz => (mem_union.mp hz).elim (hy z) (hf t le_rfl ht.le z),
      fun s hs => hf s (by omega)⟩
  · rintro ⟨hz,hf⟩
    refine ⟨fun y hy => hz y (mem_union_left _ hy),?_⟩
    intro s hs hs' z h
    rcases hs.eq_or_lt with rfl|hlt
    · exact hz z (mem_union_right _ h)
    exact hf s hlt hs' z h

theorem required_last (Y : Finset Site) (b : Bucket q) :
    required k roots 46 Y b ↔
      ∀ y ∈ Y ∪ roots 46, ∃ i, (Event.path k (b i)).site 46 = y := by
  constructor
  · rintro ⟨hy,hf⟩ y h
    exact (mem_union.mp h).elim (hy y) (hf 46 le_rfl le_rfl y)
  · intro h
    refine ⟨fun y hy => h y (mem_union_left _ hy),?_⟩
    intro s hs hs' z hz
    obtain rfl : s = 46 := by omega
    exact h z (mem_union_right _ hz)

#print axioms required_next
#print axioms required_last
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
