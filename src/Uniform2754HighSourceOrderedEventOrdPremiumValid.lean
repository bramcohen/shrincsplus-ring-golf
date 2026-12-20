import Uniform2754HighSourceOrderedEventOrdPremiumBlock
import Uniform2754HighSourceOrderedEventDayCover

/-! On a fixed helper readout, every required day is resolved by a helper
or belongs to the joint mask of open siblings. No pin count is assumed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))

def blockDay (d : ↥R) : ℕ := a + d.val.val

def coverBits (S : Finset ↥R) : Res :=
  fun d => decide (∃ i ∈ S, i.val = d)

def combined (f : Fin q → RE) (S : Finset ↥R) : Option (Fin q) → RE
  | none => ⟨coverBits R S, St.b⟩
  | some i => f i

theorem valid_combined (b : Bucket q) (f : Fin q → RE)
    (hf : ∀ i d, (f i).r d = true ↔ resolves k x (b i) (a + d.val))
    (hv : BlockValid k x a R b) :
    resolvedEvent R (fun o =>
      (combined R f (openMask k (Event.path k x) (blockDay a R) b) o).r) := by
  intro d hd
  by_cases h : ∃ i, resolves k x (b i) (a + d.val)
  · obtain ⟨i,hi⟩ := h
    exact ⟨some i, (hf i d).mpr hi⟩
  refine ⟨none, decide_eq_true ?_⟩
  refine ⟨⟨d,hd⟩, mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  change OpenJ k b (46 - (a + d.val + 1)) (a + d.val + 1)
    (Sibling (Event.path k x) (a + d.val))
  rw [show 46 - (a + d.val + 1) = 45 - (a + d.val) by omega]
  constructor
  · rcases hv d hd with hj | ⟨i,hi⟩
    · exact hj
    · exact (h ⟨i,Or.inr hi⟩).elim
  · rintro ⟨i,hi⟩
    exact h ⟨i,Or.inl hi⟩

theorem combined_base (f : Fin q → RE) (S : Finset ↥R) :
    Gfun R (fun _ => 1) (combined R f ∅) ≤ Gfun R (fun _ => 1) (combined R f S) := by
  unfold Gfun
  simp only [mul_one]
  split
  · rename_i h
    have hs : resolvedEvent R (fun o => (combined R f S o).r) := by
      intro d hd
      obtain ⟨o,ho⟩ := h d hd
      cases o with
      | none => simp [combined,coverBits] at ho
      | some i => exact ⟨some i,ho⟩
    rw [if_pos hs]
  · split <;> norm_num

#print axioms valid_combined
#print axioms combined_base
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
