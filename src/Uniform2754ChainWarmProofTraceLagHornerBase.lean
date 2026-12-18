import Uniform2754ChainWarmProofTraceLagHornerRead
namespace WarmCore.Intake.Light.Lag.Horner
open Polynomial
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

-- A single recurrence over an arbitrary semiring serves both as the formal
-- polynomial and, at X=1, as a small exact bound on every coefficient.
def gap (q L : ℕ) := (q+1)*(L+1)
variable {R : Type} [CommSemiring R]

def ordinary (q L : ℕ) (x : R) :=
  1+x+x^(gap q L)+x^(gap q L+(q+1))

def promoted (q L : ℕ) (rich : Bool) (b : ℕ) (x : R) :=
  1+(if rich then 2^b else 1)*x + 2^b*x^(gap q L+(q+1))+x^(gap q L)+
   (if rich then ((2^b-1:ℕ) : R)*x^(gap q L+1) else 0)

def baseSum (q L : ℕ) (rich : Bool) (n word : ℕ) (x : R) : ℕ → R
  | 0 => 0
  | j+1 =>
    if word=0 then 0 else
    let lo := word % (1 <<< field)
    let hi := (word >>> field) % (1 <<< field)
    let acc := baseSum q L rich (n-1) (word >>> (2*field)) x j
    acc*promoted q L rich 1 x + (lo : R)*ordinary q L x ^ n +
      (hi : R)*(ordinary q L x ^ (n-1)*promoted q L rich 2 x)

theorem ordinary_eval (q L : ℕ) (x : ℕ) :
    (ordinary q L (X : ℕ[X])).eval x = ordinary q L x := by simp [ordinary]

theorem promoted_eval (q L : ℕ) (rich : Bool) (b x : ℕ) :
    (promoted q L rich b (X : ℕ[X])).eval x = promoted q L rich b x := by
  cases rich <;> simp [promoted]

theorem base_eval (q L : ℕ) (rich : Bool) (n word x j : ℕ) :
    (baseSum q L rich n word (X : ℕ[X]) j).eval x =
      baseSum q L rich n word x j := by
  induction j generalizing n word with
  | zero => simp [baseSum]
  | succ j ih =>
    by_cases h : word=0 <;> simp [baseSum,h,ih,promoted_eval,ordinary_eval]

theorem powGap (q L : ℕ) : radix ^ gap q L = 2^block q L := by
  unfold radix gap block step
  rw [←pow_mul,Nat.mul_assoc]

theorem powStride (q : ℕ) : radix ^ (q+1) = 2^step q := by
  unfold radix step
  rw [←pow_mul]

theorem unused_mod (q L n : ℕ) :
    trim q L 0 (unused q L n) = trim q L 0 (ordinary q L radix ^ n) := by
  induction n with
  | zero => simp [unused]
  | succ n ih =>
    rw [unused,trimEval,pow_succ]
    refine Eq.trans ?_ (mulEval ih (rfl : trim q L 0 (ordinary q L radix) = _))
    apply congrArg (trim q L 0)
    unfold ordinary
    rw [pow_add,powGap,powStride]
    simp only [Nat.shiftLeft_eq,pow_add,radix]
    ring

theorem plus_mod (q L : ℕ) (rich : Bool) (b v : ℕ) :
    trim q L 0 (plusC q L rich b v) = trim q L 0 (v*promoted q L rich b radix) := by
  by_cases h : v=0
  · simp [h,plusC,trim]
  rw [plusC,if_neg h,trimEval]
  apply congrArg (trim q L 0)
  unfold promoted
  rw [pow_add radix (gap q L) (q+1),pow_add radix (gap q L) 1,powGap,powStride]
  cases rich <;> simp only [Nat.shiftLeft_eq,pow_add,radix,Bool.false_eq_true,
      if_false,if_true,Nat.cast_id] <;> ring

theorem last_mod (q L : ℕ) (rich : Bool) (n word j : ℕ) :
    trim q L 0 (lastStage q L rich n word j) = trim q L 0 (baseSum q L rich n word radix j) := by
  induction j generalizing n word with
  | zero => rfl
  | succ j ih =>
    rw [lastStage,baseSum]
    split
    · rfl
    dsimp only
    apply addEval
    · apply addEval
      · exact (plus_mod _ _ _ _ _).trans (mulEval (ih _ _) rfl)
      · simpa only [Nat.cast_id] using (mulEval (q:=q) (L:=L) (j:=0)
          (x:=word % (1 <<< field)) rfl (unused_mod q L n))
    simp only [Nat.cast_id]
    split
    · next h => simp [h]
    · exact mulEval rfl ((plus_mod _ _ _ _ _).trans (mulEval (unused_mod _ _ _) rfl))

#print axioms last_mod
#print axioms base_eval
