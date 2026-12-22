import Uniform2754LightCellCheck
import Uniform2754LightWitnessWindow

/-! UNTESTED. For short rows compute both dots directly. A zero cold
field skips the corresponding tariff. No carry test or packed data. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 2600000

namespace CellBounds

def subtotal (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).sum

theorem subtotal_eq (n : ℕ) (f : ℕ → ℕ) : subtotal n f = ∑ j ∈ range n, f j := by
  unfold subtotal
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

def direct (B : CellBounds) (m : ℕ) :=
  subtotal (min 25 m+1) fun a =>
    subtotal (m-a+1) fun j =>
      (if B.cold0 a j = 0 then 0 else B.cold0 a j * B.price01 a j) +
      (if B.cold2 a j = 0 then 0 else B.cold2 a j * B.price23 a j)

def directTable (q : ℕ) (w : Window) (B : ℕ → CellBounds) (x : ℕ) :=
  let m := q-w.k-w.x-x%(q+1)-x/(q+1)
  (B x).direct m * (4096*23120)^m

theorem direct_bound {i : Fin 3} {q : ℕ} {inc fst : Bool} {w : Window}
    {F : FeeTable} {B : ℕ → CellBounds} (hq : q ≤ 28)
    (fees : FeeTableBound gridUnit q inc F) (valid : ValidWindowBounds F i q inc fst w B) :
    TableBound i q inc fst w (directTable q w B) := by
  refine tableBound_of_feeTable i q inc fst w _ hq F fees ?_
  intro x hx act nz
  have size (e l : ℕ) : q-(WideFinal.advance w e l).k-(WideFinal.advance w e l).x =
      q-w.k-w.x-e-l := by
    change q-(w.k+e+l)-w.x = _
    omega
  have drop (e l : ℕ) : q-w.k-w.x-(e+l) = q-w.k-w.x-e-l := by omega
  simp only [dotsUpper, size, drop, directTable, direct, subtotal_eq]
  refine Nat.mul_le_mul_right _ (sum_le_sum ?_)
  intro a ha
  refine sum_le_sum ?_
  intro j hj
  obtain ⟨c, d, u, v⟩ := valid x hx act nz a (mem_range.mp ha) j (mem_range.mp hj)
  have skip (r p : ℕ) : (if r = 0 then 0 else r*p) = r*p := by
    by_cases h : r = 0 <;> simp [h]
  simp only [skip]
  exact Nat.add_le_add (Nat.mul_le_mul c u) (Nat.mul_le_mul d v)

#print axioms direct_bound
end CellBounds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
