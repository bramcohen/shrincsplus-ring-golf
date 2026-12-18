import Uniform2754ChainWarmProofTraceLagHornerBase
namespace WarmCore.Intake.Light.Lag.Horner
open Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {R : Type} [CommSemiring R]

def gkeep (q L : ℕ) (w x : R) := 1+w*x+w*x^(gap q L)
def gstep (q L t : ℕ) (a b v prev x : R) :=
  v*gkeep q L 2 x+2*prev+
    if t=0 then a+b*gkeep q L 4 x else if t=1 then 4*b else 0

def gsum (q L : ℕ) (rich : Bool) (n t : ℕ) (x : R) : Lines → R
  | [] => 0
  | row::tail =>
    let a := baseSum q L rich n row.1 x (n+1)
    let b := baseSum q L rich (n-1) row.2 x n
    let v := gsum q L rich (n-1) t x tail
    let prev := if t=0 then 0 else gsum q L rich (n-1) (t-1) x tail
    gstep q L t a b v prev x

theorem gsum_eval (q L : ℕ) (rich : Bool) (n t x : ℕ) (D : Lines) :
    (gsum q L rich n t (X : ℕ[X]) D).eval x = gsum q L rich n t x D := by
  induction D generalizing n t with
  | nil => simp [gsum]
  | cons r D ih =>
    by_cases h : t=0 <;> by_cases h' : t=1 <;>
      simp [gsum,gstep,gkeep,h,h',ih,base_eval]

theorem step_mod (q L t a b v prev : ℕ) :
    trim q L t (midStep q L t a b v prev) = trim q L t (gstep q L t a b v prev radix) := by
  rw [midStep,trimEval]
  apply congrArg (trim q L t)
  unfold gstep gkeep
  rw [powGap]
  have z : (if v=0 then 0 else v+(v <<< (width+1))+(v <<< (block q L+1))) =
      v*(1+2*radix+2*2^block q L) := by
    split
    · next h => simp [h]
    simp only [Nat.shiftLeft_eq,pow_add,radix]
    ring
  rw [z]
  by_cases h : t=0
  · simp only [h,if_true,Nat.shiftLeft_eq,pow_add,radix]
    ring
  · simp only [h,if_false]

theorem pushG_len (q L a b t prev : ℕ) (V : Vector) :
    (pushG q L a b t prev V).length = V.length := by
  induction V generalizing t prev <;> simp_all [pushG]

theorem middle_len (q L : ℕ) (rich : Bool) (n : ℕ) (D : Lines) :
    (middle q L rich n D).length = L+1 := by
  induction D generalizing n <;> simp_all [middle,pushG_len]

theorem pushG_get (q L a b t prev : ℕ) (V : Vector) {j : ℕ} (h : j<V.length) :
    (pushG q L a b t prev V).getD j 0 =
      midStep q L (t+j) a b (V.getD j 0) (if j=0 then prev else V.getD (j-1) 0) := by
  induction V generalizing j t prev with
  | nil => simp at h
  | cons v V ih =>
    cases j with
    | zero => simp [pushG,List.getD]
    | succ j =>
      have h' : j < V.length := by simpa using h
      change (pushG q L a b (t+1) v V).getD j 0 = _
      rw [ih _ _ h',show t+1+j=t+j.succ by omega]
      cases j <;> simp [List.getD]

theorem middle_mod (q L : ℕ) (rich : Bool) (n t : ℕ) (D : Lines) (ht : t≤L) :
    trim q L t ((middle q L rich n D).getD t 0) = trim q L t (gsum q L rich n t radix D) := by
  induction D generalizing n t with
  | nil => simp [middle,gsum,List.getD,List.getElem?_replicate,show t<L+1 by omega]
  | cons r D ih =>
    rw [middle,gsum,pushG_get _ _ _ _ _ _ _ (by rw [middle_len]; omega),Nat.zero_add,step_mod]
    unfold gstep
    apply addEval
    · apply addEval
      · exact mulEval (ih _ _ ht) rfl
      · apply mulEval rfl
        split
        · rfl
        · exact weaken (ih _ _ (by omega)) (by omega)
    split
    · exact addEval (weaken (last_mod _ _ _ _ _ _) (by omega))
        (mulEval (weaken (last_mod _ _ _ _ _ _) (by omega)) rfl)
    split
    · exact mulEval rfl (weaken (last_mod _ _ _ _ _ _) (by omega))
    · rfl

#print axioms middle_mod
#print axioms gsum_eval
