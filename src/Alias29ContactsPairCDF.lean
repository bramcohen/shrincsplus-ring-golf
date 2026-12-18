import Alias29ContactsPairIdle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10800
variable (u b : ℕ) (f : Fin 4 → Bool) (g : Status) (p : Option Bool)
  (v : Bool) (t : Quad) (R : ℕ)
def oneCount (b : ℕ) (r : Choice) (t : Quad) :=
  let e := r.run.atom 1
  if visits b e t then countAt (Paths.packed b) (restrictTo b e t) else 0

def stayNum (r : Choice) (R : ℕ) : ℕ :=
  if r.shape ≠ .dark ∧ (r.shape.atSlot 3).live=true then R else 1

def sliceNum (r : Choice) :=
  rawNum g p v r * oneCount b r t * stayNum r R

def booth (l : Role) :=
  ((offers g u b f l).map (sliceNum b g p v t R)).sum

theorem countValue (r : Choice) (ht : ∀ i, t i ≤ cap b+1) :
    (oneCount b r t:ℚ) = ∑ z : Fin (radix b), Masks.ind (offerAt b (r.run.atom 1) z ≤ t) := by
  simp only [oneCount,countedSends b _ _ ht,offerIff,Masks.ind]
  split
  · rename_i h
    simp only [h,true_and,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rename_i h
  simp [h]

theorem sliceValue (r : Choice) (ht : ∀ i, t i ≤ cap b+1) :
    (sliceNum b g p v t R r : ℚ) = 16 * slice b g p v t R r := by
  rw [sliceNum,Nat.cast_mul,Nat.cast_mul,rawScale,countValue b t r ht]
  simp only [slice,stayNum,Nat.cast_ite,Nat.cast_one,singleStay,sum_mul,mul_sum,mul_assoc]

theorem boothValue (l : Role) (ht : ∀ i, t i ≤ cap b+1) :
    (booth u b f g p v t R l:ℚ) = 16 * single u b f l g p v t R := by
  rw [singleList,booth]
  induction offers g u b f l with
  | nil => simp
  | cons a l ih => simp [ih,sliceValue b g p v t R a ht,mul_add]
#print axioms boothValue
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
