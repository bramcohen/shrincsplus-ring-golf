import Uniform2754IncompleteD1Sweep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest

theorem sweepSkip {g d l y : ℤ} {b : ℕ}
    (no : ∀ z ∈ moves g b d l y, (arcs g b).left z ≠ l+1)
    (w : Spot → ℚ) (c r : ℕ) (need : Bool) :
    replay g b d w (c+1) l y need r = replay g b d w (c+1) (l+1) y need r := by
  have e : moves g b d l y = moves g b d (l+1) y := by
    ext x
    specialize no x
    simp only [sweepMoves,mem_filter] at no ⊢
    constructor
    · intro h
      have := no h
      exact ⟨h.1,h.2.1,by omega,h.2.2.2⟩
    intro h
    exact ⟨h.1,h.2.1,by omega,h.2.2.2⟩
  simp only [replay,e]

theorem sweepCeiling {g d l y : ℤ} {b : ℕ} (hl : 0 ≤ l) (w : Spot → ℚ)
    (c r : ℕ) (need : Bool) (B : ℤ → ℚ) (nn : ∀ i, 0 ≤ B i)
    (down : ∀ i, l ≤ i → i < y+d → B (i+1) ≤ B i)
    (charge : ∀ z ∈ moves g b d l y,
      liftMark (w z) (replay g b d w c (y+d) ((arcs g b).right z)
        (need && decide (z.1+1 ≠ b))) r + B ((arcs g b).left z) ≤ B ((arcs g b).left z - 1)) :
    replay g b d w (c+1) l y need r ≤ B l := by
  suffices ∀ n : ℕ, ∀ i : ℤ, l ≤ i → y+d ≤ i+n →
      replay g b d w (c+1) i y need r ≤ B i from
    this (y+d-l).toNat l le_rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi top
    have e : moves g b d i y = ∅ := by
      ext z
      simp only [sweepMoves,mem_filter,notMem_empty,iff_false]
      intro hz
      omega
    rw [replay,e,sum_empty]
    exact nn _
  | succ n ih =>
    intro i hi top
    by_cases stop : y+d ≤ i
    · exact ih i hi (by omega)
    have h := ih (i+1) (by omega) (by omega)
    by_cases e : ∃ z ∈ moves g b d i y, (arcs g b).left z = i+1
    · obtain ⟨z,hz,eq⟩ := e
      have hz' : z ∈ moves g b d l y := by
        simp only [sweepMoves,mem_filter] at hz ⊢
        exact ⟨hz.1,hz.2.1,by omega,hz.2.2.2⟩
      have pay := charge z hz'
      rw [eq,add_sub_cancel_right] at pay
      rw [sweepStep (by omega) hz eq]
      exact (add_le_add le_rfl h).trans pay
    push Not at e
    rw [sweepSkip e]
    exact h.trans (down i hi (by omega))

#print axioms sweepCeiling
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
