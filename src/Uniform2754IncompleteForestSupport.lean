import Uniform2754IncompletePrefixReplay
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

theorem constantReplay (g : ℤ) (h : ℕ) (gap : ℤ) (x y : Spot → ℚ)
    (c : ℕ) (l a : ℤ) (need : Bool) :
    replay g h gap x c l a need 0 = replay g h gap y c l a need 0 := by
  induction c generalizing l a need with
  | zero => rfl
  | succ c ih =>
    simp only [replay,liftMark,ih]

theorem outsideReplay (g : ℤ) (h : ℕ) (gap : ℤ) (x : Spot → ℚ)
    (c : ℕ) (l a : ℤ) (need : Bool) (r : ℕ) (beyond : c < r) :
    replay g h gap x c l a need r = 0 := by
  induction c generalizing l a need r with
  | zero => simp [replay,show r ≠ 0 by omega]
  | succ c ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [replay]
    apply sum_eq_zero
    intro i _
    rw [liftMark,ih _ _ _ (r+1) (by omega),ih _ _ _ r (by omega),mul_zero,zero_add]

#print axioms constantReplay
#print axioms outsideReplay
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
