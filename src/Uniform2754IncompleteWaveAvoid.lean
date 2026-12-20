import Uniform2754IncompleteTerminalTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteWord (Law Dist push start)
variable {M a : ℕ}

theorem keepsLeft {m h : ℕ} (keep : M &&& a = a) (join : m &&& h = M) :
    m &&& a = a := by
  calc
    m &&& a = m &&& (M &&& a) := congrArg (fun x => m &&& x) keep.symm
    _ = a := by rw [←join,←Nat.and_assoc,←Nat.and_assoc,Nat.and_self,join,keep]

theorem pushKeep (p : Law) (ratio : ℚ≥0) (x y : Dist)
    (h : ∀ m i, m &&& a = a → x m i = y m i) (keep : M &&& a = a) (I : ℕ) :
    push p a ratio x M I = push p 0 ratio y M I := by
  unfold push
  refine sum_congr rfl fun m _ => sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  by_cases j : m &&& b = M
  · have left := keepsLeft keep j
    have right := keepsLeft keep ((Nat.and_comm b m).trans j)
    simp only [left,right,h _ _ left,Nat.and_zero]
  simp [j]

theorem startKeep (p : ℕ → ℚ≥0) (fee : ℚ≥0) (k M I : ℕ) (keep : M &&& a = a) :
    _root_.Uniform2754.IncompleteWord.start p fee a k M I = _root_.Uniform2754.IncompleteWord.start p fee 0 k M I := by
  induction k generalizing M I with
  | zero => rfl
  | succ k ih =>
    rw [_root_.Uniform2754.IncompleteWord.start,_root_.Uniform2754.IncompleteWord.start]
    exact pushKeep _ _ _ _ ih keep I

theorem keepLow (M : ℕ) (hm : M < 16) : M &&& (M%8) = M%8 := by
  interval_cases M <;> decide

#print axioms startKeep
#print axioms keepLow
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
