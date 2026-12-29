import Uniform2752LargeSweepSchedule

/-! Connect the physical counts to the state and crossing tests of the sweep walk. -/
set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace MiddleBand
variable {q : ℕ}

theorem survivors_next (k : Fin 3) (a : Bucket q) (r : Ticket) (b c : Fin 9)
    (next : c.val = b.val + 1) :
    survivors k a r b = entering (physical k q) a r c := by
  rw [entering_eq]
  have shift : 4 * c.val + 0 = 4 * b.val + 4 := by omega
  simp only [survivors,centers,centralLabels,shift]

#print axioms survivors_next
end MiddleBand
namespace LargePort.SweepMatrix

theorem sweep_bracket_iff {e m : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.bracket (MiddleBand.endpoints true false) m e ↔
      m ≤ e ∧ (e = 1 ∨ preceding e < m) := by
  have first : 1 ∈ MiddleBand.endpoints true false := by simp [MiddleBand.endpoints]
  have pos : ∀ f ∈ MiddleBand.endpoints true false, 1 ≤ f := by
    intro f hf
    simp [MiddleBand.endpoints] at hf
    omega
  constructor
  · rintro ⟨h,least⟩
    refine ⟨h,?_⟩
    by_cases h1 : e = 1
    · exact Or.inl h1
    right
    have hm : 0 < m := by
      have := pos e he
      by_contra! z
      have := least 1 first (by omega)
      omega
    suffices preceding e ≤ m - 1 by omega
    apply Finset.sup_le_iff.mpr
    intro f hf
    obtain ⟨mem,lt⟩ := mem_filter.mp hf
    change f ≤ m - 1
    by_contra! gt
    exact (not_le.mpr lt) (least f mem (by omega))
  · rintro ⟨h,one | gt⟩
    · exact ⟨h,fun f hf _ => one.le.trans (pos f hf)⟩
    refine ⟨h,fun f hf mf => ?_⟩
    by_contra! lt
    have le : f ≤ preceding e := Finset.le_sup (f := id) (mem_filter.mpr ⟨hf,lt⟩)
    omega

theorem peak_crossing {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    {e : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.atPeak k true false e a r ↔
      MiddleBand.sweepAllowed (MiddleBand.physical k q) a r ∧
        (∀ b, MiddleBand.adjusted k a r b (MiddleBand.survivors k a r b) ≤ e) ∧
        (e = 1 ∨ ∃ b, preceding e < MiddleBand.adjusted k a r b (MiddleBand.survivors k a r b)) := by
  unfold MiddleBand.atPeak
  rw [sweep_bracket_iff he,MiddleBand.peak_le,← not_le,MiddleBand.peak_le,not_forall]
  simp only [not_le]
  rfl

#print axioms peak_crossing
end LargePort.SweepMatrix
end
end Short2755.Primary.RootGame.Alias29.Reentry
