import Uniform2754IncompleteTerminalCurve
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
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold
open _root_.Uniform2754.IncompleteWord (Law Dist push)
variable {r : ℕ} {p : Schedule}

theorem freshCurve {f : ℕ → ℕ → ℚ≥0} (a : ∀ i, Curve r (fun e => f e i))
    (w : ℕ → ℚ≥0) (b : ℕ) (paid : Bool) (M : ℕ) (s : Bool) :
    Curve r (fun e => freshLaw w (f e) b paid M s) := by
  unfold freshLaw
  apply Curve.add
  · apply Curve.cond
    · exact (a 0).mul (Curve.const _ _)
    exact Curve.const _ _
  exact Curve.sum fun j _ => (a _).mul (Curve.const _ _)

theorem pushCurve {L : ℕ → Law} {src : ℕ → Dist}
    (law : ∀ m s, Curve r (fun e => L e m s))
    (start : ∀ m i, Curve r (fun e => src e m i)) (ratio : ℚ≥0) (M I : ℕ) :
    Curve r (fun e => push (L e) 0 ratio (src e) M I) := by
  unfold push
  refine Curve.sum fun m _ => Curve.sum fun h _ => Curve.sum fun s _ => ?_
  apply Curve.cond
  · exact (start _ _).mul ((law _ _).mul (Curve.const _ _))
  exact Curve.const _ _

theorem distCurve {L F : ℕ → Law}
    (lo : ∀ m s, Curve r (fun e => L e m s))
    (hi : ∀ m s, Curve r (fun e => F e m s))
    (w : ℕ → ℚ≥0) (fee : ℚ≥0) (k n M I R : ℕ) :
    Curve r (fun e => endDist w fee (L e) (F e) k n M I R) := by
  induction n generalizing M I R with
  | zero =>
    simp only [endDist]
    exact Curve.const _ _
  | succ n ih =>
    simp only [endDist,mpush]
    apply Curve.add
    · exact pushCurve (src:=fun e m i => endDist w fee (L e) (F e) k n m i R)
        lo (fun m i => ih m i R) _ _ _
    apply Curve.cond
    · exact pushCurve (src:=fun e m i => endDist w fee (L e) (F e) k n m i (R-1))
        hi (fun m i => ih m i (R-1)) _ _ _
    exact Curve.const _ _

theorem Prices.table (a : Prices r p) (S : _root_.Uniform2754.IncompleteLaw.Spec)
    (b : ℕ) (paid : Bool) (k n M I R : ℕ) :
    Curve r (fun e => tableOf S (p e) b paid k n M I R) := by
  unfold tableOf
  refine Curve.sum fun w _ => ?_
  exact distCurve (freshCurve (f:=fun e i => (p e i).1) a.plain _ b paid)
    (freshCurve (f:=fun e i => (p e i).2) a.mark _ b paid) _ _ _ _ _ _ _

#print axioms Prices.table
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
