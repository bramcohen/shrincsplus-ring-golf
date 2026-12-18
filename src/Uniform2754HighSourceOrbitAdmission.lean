import Uniform2754HighSourceOrbitSeats
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
set_option linter.constructorNameAsVariable false

variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
structure Allocation (n m : ℕ) extends Stages k y n m where
  seat : Fin m → Seat k y n (m-1)

def admission (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (z : Ticket) :=
   ((Masks.ind (0<c)*routeCost k y (c-1) m v.same.plan b)*Masks.ind (Twin.centered p (Event.path k y) z)) +
   (routeCost k y c m v.absent.plan b*Masks.ind (¬Twin.centered p (Event.path k y) z) +
    ∑ j,occupied k y p c (v.used j) (v.seat j) b z)

theorem admissionBound (p : Ticket → Path) (h : Seeded p (Event.path k y) (i+1))
    (c : ℕ) (v : Allocation k y n m) (b : Bucket n) :
    avg (admission k y p c v b) ≤ stageCost k i y c v.toStages b := by
  unfold admission stageCost
  rw [avgPlus,avgMultiple,centerMass h,avgPlus,avgMultiple,otherMass h,avgSeries,mul_sum]
  apply add_le_add
  · exact le_of_eq (by ring)
  apply add_le_add
  · exact le_of_eq (mul_comm _ _)
  exact sum_le_sum fun j _ => occupiedBound k i y p h c (v.used j) (v.seat j) b

def chosen (z : Ticket) (t : Fin 46) (out : Option Bool) :=
  match out with
  | none => z
  | some d => Twin.force t d z

theorem funded (p : Ticket → Path) (h : Seeded p (Event.path k y) (i+1))
    (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (f : Ticket → ℚ)
    (t : Fin 46) (out : Option Bool) (w : ℚ) (hw : 0≤w)
    (nn : ∀ z,0≤f z)
    (cover : ∀ z,f z ≤ w * admission k y p c v b z) :
    avg (fun z => f (chosen z t out)) ≤ 2 * (w * stageCost k i y c v.toStages b) := by
  have a := avgMono cover
  rw [avgMultiple] at a
  have q := a.trans (mul_le_mul_of_nonneg_left (admissionBound k i y p h c v b) hw)
  apply le_trans _ (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℚ)≤2))
  cases out with
  | some d => exact forceUpper t d f nn
  | none =>
    have d : 0≤avg f := div_nonneg (sum_nonneg fun z _ => nn z) (by positivity)
    change avg f ≤ 2 * avg f
    linarith only [d]
#print axioms funded
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
