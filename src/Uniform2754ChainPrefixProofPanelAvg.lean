import Uniform2754ChainPrefixProofNormalize
import Uniform2754ChainPrefixProofInvoice
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed
open _root_.Alias29.Radix
variable (u b q k : ℕ) (p : Bool → ℕ) (m d : Mask) (f : Bits 4) (v : Bool)



def billed (i : Bool) (F : Mask → ℕ → ℕ → ℚ) :=
  ∑ d : Mask, invoice u b k p (needMask i d) d (F d)

theorem panelAverage (i : Bool) (F : Mask → ℕ → ℕ → ℚ) (l : populationSize k p ≤ q) :
    avg (fun x => ∑ d : Mask, let m := needMask i d
      resolve m (fun a t => readPrice q b (matrixPower u b q k p m (stencil b x) a d)
        (F d t)) / (radix b:ℚ)^q) = billed u b k p i F := by
  rw [avgSeries]
  unfold billed
  apply sum_congr rfl
  intro mask _
  let h := needMask i mask
  have div (Y : Bool → ℕ → ℚ) (c : ℚ) :
      resolve h Y / c = resolve h (fun v a => Y v a / c) := by
    unfold resolve;split <;> ring
  have mean (Y : Bits 4 → Bool → ℕ → ℚ) :
      avg (fun x => resolve h (Y x)) = resolve h (fun v a => avg (fun x => Y x v a)) := by
    unfold avg resolve
    split_ifs <;> simp only [←sum_div,sum_add_distrib,sum_sub_distrib] <;> ring
  let Y (x : Bits 4) (a : Bool) (t : ℕ) :=
    readPrice q b (matrixPower u b q k p h (stencil b x) a mask) (F mask t) / (radix b:ℚ)^q
  refine Eq.trans (b := avg (fun x => resolve h (Y x))) ?_ ?_
  · apply congrArg avg
    funext x
    exact div _ _
  rw [mean,←payExact]
  apply congrArg (resolve h)
  funext a t
  simp_rw [Y,dropIdle _ _ _ _ _ _ _ _ _ _ l]
  exact ticketEq u b k p h a mask (F mask t)

#print axioms panelAverage
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed
open _root_.Alias29.Radix
variable (u b q k : ℕ) (p : Bool → ℕ) (m d : Mask) (f : Bits 4) (v : Bool)




def marks (m : Mask) (P T : ℕ) (F : ℕ → ℕ) :=
  if m.Nonempty then P*F 2 else 4*T*F 0 + 2*(P-T)*F 1

theorem marksEq (m : Mask) (P T s : ℕ) (F : ℕ → ℕ) :
    item m P T (fun a => (F a:ℚ)/s) = (marks m P T F:ℚ)/s := by
  unfold item marks
  split <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc]

def denominator (b r : ℕ) := 4*(16*radix b)^(r+1)

theorem denCast : 4*commonUnit b k p = (denominator b (populationSize k p):ℚ) := by
  simp only [commonUnit,denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_pow]
  ring

def subtotal (i : Bool) (F : Mask → ℕ → ℕ → ℕ) :=
  ∑ d : Mask, let m := needMask i d
    ∑ s ∈ range (populationSize k p+1),
      marks m (unitCoeff u b k p m false d s) (unitCoeff u b k p m true d s)
        (fun a => F d a s)

theorem natural (i : Bool) (F : Mask → ℕ → ℕ → ℕ) (scale : ℕ) :
    billed u b k p i (fun d a s => (F d a s : ℚ) / scale) =
      (subtotal u b k p i F:ℚ) / denominator b (populationSize k p) / scale := by
  simp only [billed,invoice,subtotal,Nat.cast_sum,sum_div,denCast]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro t _
  rw [marksEq _ _ _ _ (fun a => F x a t)]
  ring

#print axioms natural
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed

theorem sameSchedule (xs : List Half) (F G : ℕ → ℕ → ℚ) (a l : ℕ)
    (eq : ∀ x y, x+y ≤ xs.length+a+l → F x y = G x y) :
    schedule xs F a l = schedule xs G a l := by
  induction xs generalizing F G with
  | nil => exact eq a l (by simp)
  | cons p xs ih =>
    simp only [List.length_cons] at eq
    apply ih (visit p F) (visit p G)
    intro x y h
    rw [visit,visit,eq x y (by omega),eq (x+1) y (by omega),eq x (y+1) (by omega)]

theorem stackSize (p r : Half) (n : ℕ) : (stack p r n).length = n := by
  cases n <;> simp [stack]

theorem fineSize (u b n : ℕ) (w : Window) (h : w.k+w.x+w.y+w.z ≤ n) :
    (Fine.grid n u b w).length = n-w.k-w.x := by
  simp only [Fine.grid,Fine.group,List.length_append,List.length_replicate,stackSize]
  omega

theorem coarseSize (u b k r n : ℕ) (h : k+r ≤ n) :
    (Coarse.grid n u b k r).length = n-k := by
  simp only [Coarse.grid,List.length_append,List.length_replicate]
  omega

#print axioms sameSchedule
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
