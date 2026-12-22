import Uniform2754IncompleteSideSuffix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
variable {D : Cover.Band Spot} {tiles : Finset Spot} {g stop : ℤ} {p : Spot → ℚ}
  {V : ℤ → ℤ → ℚ}

theorem replayBound (T : Table D tiles g stop p V) (hg : 0 ≤ g) (n : ℕ)
    (l r : ℤ) (hl : -1 ≤ l) (hr : 0 ≤ r) (le : r ≤ stop) :
    sideReplay (D.side stop) tiles g stop p n l r ≤ V r (l+1) := by
  induction n generalizing l r with
  | zero =>
    have ha : 0 ≤ l+1 := by omega
    rw [sideReplay]
    split
    · subst r
      exact T.last _ ha
    exact T.nonneg _ _ hr le ha
  | succ n ih =>
    have ha : 0 ≤ l+1 := by omega
    rw [sideReplay]
    by_cases atEnd : r = stop
    · subst r
      rw [if_pos rfl, sum_eq_zero,add_zero]
      · exact T.last _ ha
      intro z hz
      obtain ⟨_,⟨⟨_,h⟩,_,e⟩,_⟩ := mem_filter.mp hz
      exact (not_lt_of_ge h e).elim
    rw [if_neg atEnd,zero_add]
    have bound := tailBound D tiles g stop p V T r hr (lt_of_le_of_ne le atEnd)
      ((r+g).toNat+1) (l+1) ha (by omega)
    simp only [show ∀ x : ℤ, l+1 ≤ x ↔ l < x from fun x => by omega] at bound
    refine le_trans (sum_le_sum fun z hz => ?_) bound
    obtain ⟨mem,⟨⟨_,endLe⟩,_,advance⟩,_⟩ := mem_filter.mp hz
    change r < D.right z at advance
    exact mul_le_mul_of_nonneg_left
      (ih (r+g) (D.right z) (by omega) (by omega) endLe) (T.price _ mem)

#print axioms replayBound
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
