import ProgramRows
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def blend (f : ℕ → ℚ) (k : Knot) :=
  k.t * f k.j + (1-k.t) * f (k.j+1)
theorem bounds {f : ℕ → ℚ} (h : Antitone f) (k : Knot) :
    f (k.j+1) ≤ blend f k ∧ blend f k ≤ f k.j := by
  have p := h (Nat.le_succ k.j)
  unfold blend
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p k.t0]
  · linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr k.t1)]
theorem orderedBlend {f : ℕ → ℚ} (h : Antitone f) (a b : Knot) (e : a.val ≤ b.val) :
    blend f a ≤ blend f b := by
  have r : Antitone (fun j : ℕ => rho^j) := fun _ _ p => pow_le_pow_of_le_one rhoP.le rhoL.le p
  rcases lt_trichotomy a.j b.j with d|d|d
  · have p := (bounds r a).1.trans (e.trans (bounds r b).2)
    have w : b.j = a.j+1 := by
      by_contra ne
      exact (not_lt_of_ge p) ((show rho^b.j ≤ rho^(a.j+1+1) from r (by omega)).trans_lt (rhoPow _))
    have ea : a.t = 0 := by
      have z := e.trans (bounds r b).2
      change a.val ≤ rho^b.j at z
      rw [w,Knot.val] at z
      exact le_antisymm (le_of_mul_le_mul_right (by linarith) (sub_pos.mpr (rhoPow a.j))) a.t0
    have eb : b.t = 1 := by
      have z := (bounds r a).1.trans e
      change rho^(a.j+1) ≤ b.val at z
      rw [←w,Knot.val] at z
      exact le_antisymm b.t1 (le_of_mul_le_mul_right (by linarith) (sub_pos.mpr (rhoPow b.j)))
    simp [blend,ea,eb,w]
  · unfold Knot.val at e
    rw [d] at e
    have t : a.t ≤ b.t := le_of_mul_le_mul_right (by linarith) (sub_pos.mpr (rhoPow b.j))
    unfold blend
    rw [d]
    linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr (h (Nat.le_succ b.j)))]
  · exact (bounds h a).2.trans ((h (show b.j+1 ≤ a.j from d)).trans (bounds h b).1)
#print axioms orderedBlend
end
end Short2755.Primary.Trio.Track.Both
