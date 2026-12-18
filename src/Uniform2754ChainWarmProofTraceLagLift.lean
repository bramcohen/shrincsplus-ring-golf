import Uniform2754ChainWarmProofTraceLagFocus
namespace WarmCore.Intake.Light.Lag
open WarmCore.Token

/-- Change the spacing only after all common-state contributions have been collected. -/
def inflate (n b x z : Nat) :=
  accumulate (fun j => z/b^j%b * x^j) n

def smallGather (B : Cube) (q d count a h : Nat) (R : List (Point × Nat)) (k r y b x : Nat) :=
  let n := count-k
  let M := q-(count+a)+1
  let T := b^M
  let z := focusedBeam q d count a h R y b T
  accumulate (fun t => inflate M b x (z/T^t%T) * packet B count r (x^M) n t) (n+1)

def finishSmall (B : Cube) (q count a k r b x z : Nat) :=
  let M := q-(count+a)+1
  let T := b^M
  accumulate (fun t => inflate M b x (z/T^t%T) * packet B count r (x^M) (count-k) t) (count-k+1)

theorem finishEq (B : Cube) {q d count a h : Nat} {R : List (Point × Nat)} (k r : Nat)
    {y b : Nat} (x : Nat) {z : Nat}
    (eq : focusedBeam q d count a h R y b (b^(q-(count+a)+1)) = z) :
    smallGather B q d count a h R k r y b x = finishSmall B q count a k r b x z := by
  subst z
  rfl
