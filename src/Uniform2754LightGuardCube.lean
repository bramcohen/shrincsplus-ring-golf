import Uniform2754LightGuardClip
import Uniform2754ChainWarmProofTraceStreamSupport

/-! UNTESTED. At stages two and later, gone also excludes g above nine. -/
namespace WarmCore.Intake.Light.Stream
open Token

def cubeGuard (s : Setup) (n : Nat) (W : Occupancy) :=
  let ab := Setup.age s.u n
  (List.range (min s.q 9+1)).all fun l =>
    (List.range (min (s.q-l) 9+1)).all fun i =>
      (List.range (min (s.q-l-i) 9+1)).all fun g =>
        (List.range (min i 1+1)).all fun F =>
          (List.range (min g 1+1)).all fun G =>
            decide (Sparse.fold W s.q ab.1 ab.2 1 l i g F G < large) &&
              (decide (9 < l) ||
                decide (Sparse.dotProd l (entries (Sparse.sample W s.q ab.1 ab.2) l i g F G)
                  (bounds (s.stage n) l) + 2^500 ≤ large))

theorem square_of_cube (s : Setup) (n : Nat) (hn : 1 < n)
    (h : cubeGuard s n (s.state n) = true) :
    squareGuard s n (s.state n) = true := by
  unfold cubeGuard at h
  unfold squareGuard
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro i hi
  have row := List.all_eq_true.mp (List.all_eq_true.mp h l hl) i hi
  unfold Sparse.guard
  apply List.all_eq_true.mpr
  intro g hg
  by_cases small : g ≤ 9
  · have hq := List.mem_range.mp hg
    exact List.all_eq_true.mp row g (List.mem_range.mpr (by omega))
  have skip : gone n i g = true := by
    simp [gone, show n ≠ 0 by omega, hn, show 9 < g by omega]
  apply List.all_eq_true.mpr
  intro F _
  apply List.all_eq_true.mpr
  intro G _
  have chk : cell s n (s.state n) (fun _ _ _ _ _ => 0) l i g F G = true := by
    simp [cell, skip]
  have ok := (verified rfl chk).1
  simpa only [atom, Flow.enough, Sparse.fold_eq, Sparse.dot_eq, Sparse.sample_eq] using ok

#print axioms square_of_cube
end WarmCore.Intake.Light.Stream
