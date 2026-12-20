import Uniform2754IncompleteWaveAvoid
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
open _root_.Uniform2754.IncompleteWord (Law Dist push tensorPair freshOn after)
open _root_.Uniform2754.IncompleteEndFold (endDist mpush)

set_option maxHeartbeats 460000

def clean (a : ℕ) := fun j => !_root_.Uniform2754.IncompleteWord.after a j

def every := fun _ : ℕ => true

theorem fullLaw (p : ℕ → ℚ≥0) (a : ℕ) (m : ℕ) (s : Bool) :
    freshOn p (_root_.Uniform2754.IncompleteWord.after a) m s + freshOn p (clean a) m s = freshOn p every m s := by
  unfold freshOn
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases h : _root_.Uniform2754.IncompleteWord.after a j <;> simp [clean,every,h]

theorem joinPush (p : ℕ → ℚ≥0) (a : ℕ) (r : ℚ≥0) (x y : Dist) (M I : ℕ) :
    (push (freshOn p every) a r x M I + push (freshOn p (_root_.Uniform2754.IncompleteWord.after a)) a r y M I) +
      push (freshOn p (clean a)) a r y M I =
      push (freshOn p every) a r (fun m i => x m i + y m i) M I := by
  unfold push
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  split
  · rw [add_assoc,←mul_add,←add_mul,fullLaw,add_mul]
  simp

def simple (p : ℕ → ℚ≥0) (fee : ℚ≥0) (sel : ℕ → Bool) (k n : ℕ) : Dist :=
  fun M I => endDist p fee (freshOn p sel) (freshOn p sel) k n M I 0

theorem simpleStep (p : ℕ → ℚ≥0) (fee : ℚ≥0) (sel : ℕ → Bool) (k n M I : ℕ) :
    simple p fee sel k (n+1) M I =
      push (freshOn p sel) 0 (n+1:ℚ≥0)⁻¹ (simple p fee sel k n) M I := by
  unfold simple
  simp only [endDist,mpush,lt_self_iff_false,if_false,add_zero]

theorem tensorGood (p : ℕ → ℚ≥0) (fee : ℚ≥0) (a k n M I : ℕ) (keep : M &&& a = a) :
    (tensorPair p fee a k n).2 M I = simple p fee (clean a) k n M I := by
  induction n generalizing M I with
  | zero => exact startKeep _ _ _ _ _ keep
  | succ n ih =>
    rw [simpleStep,tensorPair]
    exact pushKeep (freshOn p (clean a)) (n+1:ℚ≥0)⁻¹ _ _ ih keep I

theorem tensorAll (p : ℕ → ℚ≥0) (fee : ℚ≥0) (a k n M I : ℕ) (keep : M &&& a = a) :
    (tensorPair p fee a k n).1 M I + (tensorPair p fee a k n).2 M I =
      simple p fee every k n M I := by
  induction n generalizing M I with
  | zero =>
    rw [tensorPair,zero_add]
    exact startKeep _ _ _ _ _ keep
  | succ n ih =>
    rw [simpleStep,tensorPair]
    exact (joinPush p a (n+1:ℚ≥0)⁻¹ (tensorPair p fee a k n).1 (tensorPair p fee a k n).2 M I).trans
      (pushKeep (freshOn p every) (n+1:ℚ≥0)⁻¹ _ _ ih keep I)

#print axioms tensorGood
#print axioms tensorAll
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
