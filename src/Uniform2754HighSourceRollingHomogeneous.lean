import Uniform2754HighSourceRollingVertex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Signed
noncomputable section
set_option maxHeartbeats 2200000

def atRate (r : ℚ) (f : ℕ → ℚ) (j : ℕ) :=
  mix (List.replicate j (1-2048*r,2048*r)) f 0

theorem moveDiff (f : ℕ → ℚ) (j : ℕ) :
    Seam.diff (fun i => f (i+1)) j =
    mix (List.replicate j (-2036,2048)) f 1 := by
  have a (L : Rates) (k : ℕ) : mix L (fun i => f (i+1)) k=mix L f (k+1) := by
    induction L generalizing k with
    | nil => rfl
    | cons x L ih => simp only [mix,ih]
  exact a _ 0

theorem rotate (r : ℚ) (f : ℕ → ℚ) :
    mix [(1-12*r,r)] (Seam.diff f) = Seam.diff (mix [(1-2048*r,2048*r)] f) := by
  funext j
  unfold Seam.diff
  rw [slide]
  simp only [mix,List.replicate_succ]
  ring

theorem vertexRate (r : ℚ) (f : ℕ → ℚ) (j : ℕ) :
    vertex r (Seam.diff f) j=atRate r f j := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    unfold vertex at *
    unfold atRate at *
    rw [List.replicate_succ,List.replicate_succ,←lastFirst,←lastFirst (1-2048*r,2048*r),
      ←nest,←nest,rotate,ih]

theorem mixed (L : Rates) (r : ℚ) (hr : 0<r) (c : ceiling r L)
    (f : ℕ → ℚ) (T : Table) (k : ℕ)
    (h : ∀ j,j≤L.length → atRate r f j ≤ charge r (fun i => i.factorial*T (terminal k i)) j) :
    mix L (Seam.diff f) 0 ≤ ordered T k (L.map unspent) := by
  exact vertices r hr L c _ _ (fun j b => by rw [vertexRate];exact h j b)
#print axioms mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
