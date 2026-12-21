import Uniform2754IncompleteForestChord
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
namespace Forest

theorem replayBetween {d n : ℕ} (hd : n < d) (g : ℤ) (h : ℕ) (gap : ℤ)
    {x y z : Spot → ℚ}
    (w : ∀ i ∈ slotsHere g h, Between d n (x i) (y i) (z i))
    (c : ℕ) (l a : ℤ) (need : Bool) (r : ℕ) :
    Between d n (replay g h gap x c l a need r)
      (replay g h gap y c l a need r) (replay g h gap z c l a need r) := by
  induction c generalizing l a need r with
  | zero =>
    simp only [replay]
    split
    · exact ⟨by norm_num,by norm_num,by norm_num,by simp⟩
    · exact ⟨le_rfl,le_rfl,le_rfl,by rw [zero_pow (by omega : d ≠ 0)]; positivity⟩
  | succ c ih =>
    simp only [replay]
    apply Between.sum _ _ _ _ hd
    intro i hi
    have b := w i (mem_filter.mp hi).1
    cases r with
    | zero => exact ih _ _ _ 0
    | succ r =>
      simp only [liftMark]
      exact (ih _ _ _ _).add (b.mul (ih _ _ _ _)) hd

#print axioms replayBetween
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
