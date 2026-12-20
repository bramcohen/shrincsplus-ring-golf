import Uniform2754HighSourceOrderedEventOrdGuardRelax

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
variable (k : Fin 3) (x : Ticket) {q : ℕ}

def atoms (y : Ticket) := relaxed (Event.terminal k y) (Event.terminal k x)

theorem guard_cover (H : Fin q → Ticket → Prop) (C : Finset (Fin q))
    (νC νB : Finset (Fin 3) → ℚ) (hPos : ∀ i, 0 < probability (H i))
    (hC0 : ∀ s, 0 ≤ νC s) (hC1 : ∑ s, νC s = 1)
    (hB0 : ∀ s, 0 ≤ νB s) (hB1 : ∑ s, νB s = 1)
    (hleC : ∀ i ∈ C, ∀ s, s ≠ ∅ → probability (fun y => H i y ∧ atoms k x y = s) ≤
      probability (H i) * νC s)
    (hleB : ∀ i, i ∉ C → ∀ s, s ≠ ∅ → probability (fun y => H i y ∧ atoms k x y = s) ≤
      probability (H i) * νB s) :
    probability (fun b => history H b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k x)) ≤
      probability (history H) * guardVal νC νB q C.card := by
  have h := states_dom H (atoms k x) covInd ∅ (fun i => if i ∈ C then νC else νB) hPos
    (fun i s => by by_cases h : i ∈ C <;> simp [h,hC0,hB0])
    (fun i => by by_cases h : i ∈ C <;> simp [h,hC1,hB1])
    (fun i s hs => by
      by_cases h : i ∈ C
      · simpa [h] using hleC i h s hs
      · simpa [h] using hleB i h s hs) covInd_bottom
  rw [stSum_classes,←historyProb] at h
  apply le_trans _ h
  unfold probability
  apply avgMono
  intro b
  unfold covInd Masks.ind
  have hc : Guard (Event.terminal k ∘ b) (Event.terminal k x) →
      Covered (fun i => atoms k x (b i)) := cover_relaxed _ _
  split_ifs <;> norm_num <;> tauto

#print axioms guard_cover
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
