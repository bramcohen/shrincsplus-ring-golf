import Uniform2754HighSourceCensusRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (H K : Ticket → Prop)

theorem lost_mass :
    probability H ≤ probability K + probability (fun y => H y ∧ ¬ K y) := by
  unfold probability
  rw [← avgPlus]
  apply avgMono
  intro y
  by_cases h : H y <;> by_cases k : K y <;> simp [Masks.ind,h,k]

/-- At most two tests for each of 46 dates, plus a possible initial
companion. Each date is priced under the original restriction. -/
theorem survivors (initial : Ticket → Prop) (bad : ℕ → Ticket → Prop)
    (hi : probability (fun y => H y ∧ initial y) ≤ probability H * (1/16))
    (hb : ∀ t < 46, probability (fun y => H y ∧ bad t y) ≤ probability H * (2/2048))
    (h : ∀ y, H y → ¬initial y → (∀ t < 46, ¬bad t y) → K y) :
    probability H * (1 - 1/16 - 92/2048) ≤ probability K := by
  let B := fun y => ∃ t ∈ range 46, H y ∧ bad t y
  have hp : probability B ≤ probability H * (92/2048) := by
    apply (probUnion (range 46) (fun t y => H y ∧ bad t y)).trans
    apply le_trans (b := ∑ _t ∈ range 46, probability H * (2/2048))
    · exact sum_le_sum fun t ht => hb t (mem_range.mp ht)
    rw [sum_const,card_range,nsmul_eq_mul]
    norm_num
    linarith
  have hu : probability (fun y => H y ∧ ¬(H y ∧ initial y)) ≤
      probability K + probability B := by
    apply (lost_mass _ K).trans
    refine add_le_add le_rfl ?_
    apply probMono
    rintro y ⟨⟨hy,hn⟩,hk⟩
    by_contra hb'
    exact hk (h y hy (fun i => hn ⟨hy,i⟩)
      (fun t ht a => hb' ⟨t,mem_range.mpr ht,hy,a⟩))
  linarith [lost_mass H (fun y => H y ∧ initial y)]

#print axioms survivors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
