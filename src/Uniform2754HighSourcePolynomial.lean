import Uniform2754HighSourceShiftMoment
import Mathlib.Tactic.Ring
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
set_option maxHeartbeats 2500000

structure Offer where
  wait : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def chooseOrdered : List Offer → ℕ → ℕ → ℕ → ℕ
  | [],_,_,_ => 1
  | z::zs,b,c,d =>
    z.wait * chooseOrdered zs b c d +
    z.b * b * chooseOrdered zs (b-1) c d +
    z.c * c * chooseOrdered zs b (c-1) d +
    z.d * d * chooseOrdered zs b c (d-1)

abbrev Row := ℕ → ℕ → ℕ → ℕ
def polynomial : List Offer → Row → ℕ
  | [],r => r 0 0 0
  | z::zs,r =>
    z.wait * polynomial zs r +
    z.b * polynomial zs (fun i j l => r (i+1) j l) +
    z.c * polynomial zs (fun i j l => r i (j+1) l) +
    z.d * polynomial zs (fun i j l => r i j (l+1))

def falling (b c d : ℕ) : Row := fun i j l =>
  b.descFactorial i * c.descFactorial j * d.descFactorial l

theorem shift (b i : ℕ) :
    b.descFactorial (i+1) = b * (b-1).descFactorial i := by
  cases b with
  | zero => simp
  | succ b => rw [Nat.succ_descFactorial_succ,Nat.succ_sub_one]

theorem linear (zs : List Offer) (x : ℕ) (r : Row) :
    polynomial zs (fun i j l => x * r i j l) = x * polynomial zs r := by
  induction zs generalizing r with
  | nil => rfl
  | cons z zs ih =>
    simp only [polynomial,ih]
    ring

theorem ordered (zs : List Offer) (b c d : ℕ) :
    polynomial zs (falling b c d) = chooseOrdered zs b c d := by
  induction zs generalizing b c d with
  | nil => simp [chooseOrdered,polynomial,falling]
  | cons z zs ih =>
    have B : (fun i j l => falling b c d (i+1) j l) =
        (fun i j l => b * falling (b-1) c d i j l) := by
      funext i j l
      unfold falling
      rw [shift]
      ring
    have C : (fun i j l => falling b c d i (j+1) l) =
        (fun i j l => c * falling b (c-1) d i j l) := by
      funext i j l
      unfold falling
      rw [shift]
      ring
    have D : (fun i j l => falling b c d i j (l+1)) =
        (fun i j l => d * falling b c (d-1) i j l) := by
      funext i j l
      unfold falling
      rw [shift]
      ring
    rw [polynomial,B,C,D,linear,linear,linear,chooseOrdered,ih,ih,ih,ih]
    ring
#print axioms ordered
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
