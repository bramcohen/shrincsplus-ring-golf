import Uniform2754ChainPrefixProofBound
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


def valueAt (xs : List Half) (r : ℚ) :=
  (xs.map (fun p => 1 + p.1*r + p.2*r)).prod

theorem atScale (xs : List Half) (r c : ℚ) (a l : ℕ) :
    schedule xs (fun i j => c*r^(i+j)) a l = c * valueAt xs r * r^(a+l) := by
  induction xs generalizing c with
  | nil => simp [schedule,valueAt]
  | cons p ps ih =>
    have v : visit p (fun i j => c*r^(i+j)) =
        fun i j => (c*(1+p.1*r+p.2*r))*r^(i+j) := by
      funext i j
      simp only [visit,show i+1+j=i+j+1 by omega,←Nat.add_assoc,pow_succ]
      ring
    rw [schedule,v,ih]
    simp only [valueAt,List.map_cons,List.prod_cons]
    ring

theorem runAdd (xs : List Half) (F G : ℕ → ℕ → ℚ) (a l : ℕ) :
    schedule xs (fun i j => F i j + G i j) a l =
      schedule xs F a l + schedule xs G a l := by
  induction xs generalizing F G with
  | nil => rfl
  | cons p ps ih =>
    have v : visit p (fun i j => F i j + G i j) =
        fun i j => visit p F i j + visit p G i j := by
      funext i j;unfold visit;ring
    rw [schedule,v,ih,schedule,schedule]

def stopAt (cut : ℕ) (F : ℕ → ℕ → ℚ) (a l : ℕ) :=
  if a+l < cut then F a l else 0

theorem truncate (xs : List Half) (h : Safe xs) (F : ℕ → ℕ → ℚ)
    (nn : ∀ i j, 0 ≤ F i j) (cut : ℕ) (D r t : ℚ)
    (hd : 0 ≤ D) (hr : 0 ≤ r) (ht : 1 ≤ t)
    (cap : ∀ i j, cut ≤ i+j → F i j ≤ D * r^(i+j)) :
    schedule xs F 0 0 ≤ schedule xs (stopAt cut F) 0 0 +
      D / t^cut * valueAt xs (r*t) := by
  have pos : 0 < t := by linarith
  have v (i j : ℕ) : F i j ≤ stopAt cut F i j + D / t^cut * (r*t)^(i+j) := by
    unfold stopAt
    split
    · exact le_add_of_nonneg_right (by positivity)
    rename_i ne
    rw [zero_add,mul_pow]
    have p := le_of_not_gt ne
    refine (cap i j p).trans ?_
    have y := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht p)
      (show 0 ≤ D / t^cut * r^(i+j) by positivity)
    rw [←mul_assoc]
    refine le_trans (le_of_eq ?_) y
    field_simp
  have ri := runMono h nn v 0 0
  rw [runAdd,atScale] at ri
  simpa using ri

#print axioms truncate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
