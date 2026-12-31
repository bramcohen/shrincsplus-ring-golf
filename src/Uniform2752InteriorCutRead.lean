import Uniform2752InteriorSuffixBlock
import Uniform2752InteriorSuffixFlag
import Uniform2752InteriorParamCheck

/-! Read either component at a cut, or finish the separate calculation. See InteriorCutRead2752. -/
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Uniform2752InteriorBandTargets

theorem suffix_read (d f : ℕ) (x y : Vec) (bs : List BlockIn) (g i : ℕ) :
    let a := bs.foldl (qblockStep d f) ([(0,qvec x),(4,qvec y)],[])
    let b := bs.foldl (blockStep d f) ([(0,x),(4,y)],[])
    PairLE (qat ((qlookup a.1 g).getD []) i) (at0 ((lookup b.1 g).getD []) i) := by
  exact vec_at (read_le (suffix_le flag_le d f x y bs).1 g .nil) i

theorem zip_le {v : QVec} {w : Vec} (h : VecLE v w) (init : List ℕ)
    (a : ℚ) (b : ℕ) (le : a ≤ b) :
    (init.zip v).foldl (fun s p => s + (p.1 : ℚ) * p.2.2) a ≤
      (((init.zip w).foldl (fun s p => s + p.1 * p.2.2) b : ℕ) : ℚ) := by
  induction h generalizing init a b with
  | nil => cases init <;> exact le
  | cons head _ ih =>
    cases init with
    | nil => exact le
    | cons n ns =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      apply ih
      rw [Nat.cast_add,Nat.cast_mul]
      exact add_le_add le (mul_le_mul_of_nonneg_left head.2 (Nat.cast_nonneg _))

theorem recur_of_value {d f : ℕ} {x y : Vec} {bs : List BlockIn}
    {init : List ℕ} {z : ℕ} (ev : value d f x y bs init = some z) :
    RecurTarget d f x y bs init := by
  refine ⟨z,ev,?_⟩
  simp only [value] at ev
  split at ev
  · rw [← Option.some.inj ev]
    exact zip_le (read_le (suffix_le flag_le d f x y bs).1 0 .nil) init 0 0 (by simp)
  · contradiction

#print axioms suffix_read
#print axioms zip_le
#print axioms recur_of_value
end Uniform2752InteriorBandTargets

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold
namespace Bands.Inputs
noncomputable section

def roundedAt (p : Inputs) (b : ℕ) :=
  (p.blocks.take (11-b)).foldl (blockStep p.den p.front) ([(0,p.T0),(4,p.T4)],[])

theorem cut_read (p : Inputs) (b g i : ℕ) :
    PairLE (qat (p.vector b 0 g) i)
      (at0 ((lookup (p.roundedAt b).1 g).getD []) i) :=
  suffix_read p.den p.front p.T0 p.T4 (p.blocks.take (11-b)) g i

#print axioms cut_read
end
end Bands.Inputs

namespace Joint.History
open Bands
noncomputable section

def ExactSource.toCheck {k : Fin 3} {q : ℕ} {S : Source k q} {c : Case}
    (h : ExactSource S c) {f : Kernel}
    (ev : h.p.roundedValue = some (f k q c (previous k q c))) :
    SourceCheck S c f := by
  unfold Inputs.roundedValue at ev
  exact ⟨h,recur_of_value ev,ev⟩

#print axioms ExactSource.toCheck
end
end Joint.History
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold
