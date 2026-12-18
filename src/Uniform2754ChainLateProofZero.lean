import Uniform2754ChainLateProofSupport
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def needsProjection (j : Fin 44) (i : Fin 28) :=
  j.val < 40 ∧ (if j.val ≤ 34 then 10 else if j.val = 35 then 9 else 11) ≤ i.val + 1

theorem projectedZero (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val)
    (no : ¬ needsProjection j i) : projected j k i = 0 := by
  apply sum_eq_zero
  intro m _
  by_cases o : ordered j m
  · exact if_pos o
  rw [if_neg o,part,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece,
    impossibleClass,mul_zero]
  unfold feasible span
  unfold ordered at o
  unfold needsProjection at no
  split_ifs at * <;> omega

theorem reduced (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val) :
    cell j k i = direct j k i + (if needsProjection j i then projected j k i else 0) +
      (if j.val < 34 then incomplete j k i else 0) := by
  rw [splitCell]
  by_cases h : needsProjection j i
  · by_cases r : j.val < 34 <;> simp [h,incomplete,r]
  by_cases r : j.val < 34 <;> simp [h,incomplete,r,projectedZero j k i hj h]
#print axioms reduced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
