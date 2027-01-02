import Uniform2754RimArithmeticStreamTotal
import Uniform2754RimArithmeticDoubleCheck
import Uniform2754RimArithmeticDefLater
import Uniform2754RimArithmeticScaleJobInterface2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxRecDepth 18000
set_option maxHeartbeats 200000

def core : Moments := fun z i j =>
  if j = 0 ∧ i ≤ 3 then centerSmall i
  else if j = 1 ∧ i = 0 then 0
  else if z = (0,0) ∧ j = 1 ∧ i ≤ 2 then Linear.v i
  else if z = (0,0) ∧ j = 2 ∧ i ≤ 1 then Linear.w i
  else if z = (0,1) ∧ j = 1 ∧ i = 1 then Linear.side 1
  else if z = (1,0) ∧ j = 1 ∧ i = 1 then Linear.side 1
  else later z i j

theorem core_eq : core = later := by
  funext z i j
  unfold core
  split
  · next h => rw [h.1]; exact (laterCenter03 z i h.2).symm
  split
  · next h => rw [h.1,h.2]; exact (laterZero01 z).symm
  split
  · next h => rw [h.1,h.2.1]; exact Linear.v_later i (by omega)
  split
  · next h => rw [h.1,h.2.1]; exact Linear.w_eq i (by omega)
  split
  · next h => rw [h.1,h.2.1,h.2.2]; exact Linear.side_eq sideFront_left 1 (by decide)
  split
  · next h => rw [h.1,h.2.1,h.2.2]; exact Linear.side_eq sideFront_right 1 (by decide)
  · rfl

def patch (T : Moments) (z : Cut) (h : ℕ) (k : ℤ) : Moments := fun v i j =>
  if v = z ∧ i = 0 ∧ j = h then k else T v i j

theorem patch_eq {T : Moments} (ht : T = later) {z : Cut} {h : ℕ} {k : ℤ}
    (hk : later z 0 h = k) : patch T z h k = later := by
  funext v i j
  unfold patch
  split
  · next e => rw [e.1,e.2.1,e.2.2]; exact hk.symm
  · rw [ht]

def earlyWork (T : Moments) (j : Job) : ℤ :=
  ((List.range 4).map fun f => (Nat.choose 3 f : ℤ) *
    efficientDot j.p f (fun i => fastCombined 179 T j.before j.after i (3-f))).sum

theorem earlyWork_eq (T : Moments) : earlyWork T = work 179 T 0 3 := by
  funext j
  simp only [earlyWork,work,fastCombined_eq,efficientDot_eq,show 3+1 = (4:ℕ) from rfl]

theorem early_sum {T : Moments} (ht : T = later) :
    batch earlyJobs (earlyWork T) 0 456 = numerator 0 3 := by
  have e := all_batches bank9 bank7 179 T (0,0) 0 3 456 (le_of_eq
    ((congrArg List.length earlyJobs_eq).trans earlyJobs_length))
  rw [earlyJobs_eq,← earlyWork_eq] at e
  exact e.trans (congrArg (fun U => block [9,8,7,6] 179 U (0,0) 0 3) ht)

#print axioms core_eq
#print axioms early_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
