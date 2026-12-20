import Uniform2754HighSourceOrderedEventOrdPremiumMissing

/-! Record which required children a helper supplies at a date. Both
children of the same parent use one readout, including the case where
the helper also resolves a Direct day. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3)

def supplied (t : ℕ) (Z : Finset Site) (y : Ticket) : Finset Site :=
  (kids Z).filter fun c => ∃ d, step ((Event.path k y).site t) d = c

def outstanding (Z : Finset Site) (f : Fin q → Finset Site) : Finset Site :=
  (kids Z).filter fun c => ¬ ∃ i, c ∈ f i

theorem outstanding_iff (t : ℕ) (Z : Finset Site) (b : Bucket q) (c : Site) :
    c ∈ outstanding Z (fun i => supplied k t Z (b i)) ↔
      c ∈ kids Z ∧ ¬ (Sent (Event.tapes k b) t c ∨ Visited (Event.tapes k b) (t+1) c) := by
  rw [closed_iff_parent]
  unfold outstanding supplied
  by_cases hc : c ∈ kids Z
  · simp only [mem_filter,hc,true_and]
    rfl
  · simp [hc]

theorem joined_step (n t : ℕ) (Z : Finset Site) (b : Bucket q) :
    (∀ z ∈ Z, Joined (Event.tapes k b) (n+1) t z) ↔
    ∀ c ∈ outstanding Z (fun i => supplied k t Z (b i)),
      Joined (Event.tapes k b) n (t+1) c := by
  rw [ev_succ]
  constructor
  · intro h c hc
    obtain ⟨hm,hn⟩ := (outstanding_iff k t Z b c).mp hc
    exact (h c hm).resolve_right fun hs => hn (Or.inl hs)
  · intro h c hc
    by_cases hcl : Sent (Event.tapes k b) t c ∨ Visited (Event.tapes k b) (t+1) c
    · rcases hcl with hs|hv
      · exact Or.inr hs
      · exact Or.inl (visitedJoined _ _ _ _ hv)
    exact Or.inl (h c ((outstanding_iff k t Z b c).mpr ⟨hc,hcl⟩))

#print axioms joined_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
