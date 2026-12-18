import Uniform2754RimArithmeticQuadratic
import Uniform2754RimArithmeticEndTwo
import Uniform2754RimArithmeticDefTwo
import Uniform2754RimArithmeticScaleFront

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
namespace Quadratic
open Pool
set_option maxHeartbeats 1200000

theorem k011 (p : Pattern) : kernel p 0 1 1 = 32400^77 * (rankTwo p).y := by
  simp only [kernel,coeff_alias,rankTwo_y]

theorem k021 (p : Pattern) : kernel p 0 2 1 = 32400^76 * (2 * (rankTwo p).xy) := by
  simp only [kernel,coeff021,rankTwo_xy]
  rw [doubleSum words (fun t => x 0 p t * y 0 p t)]

theorem k022 (p : Pattern) : kernel p 0 2 2 = 32400^76 * (rankTwo p).yy := by
  simp only [kernel,coeff022,rankTwo_yy]

theorem k101 (p : Pattern) : kernel p 1 0 1 = 32400^77 * (rankTwo p).b := by
  simp only [kernel,coeff_center,rankTwo_b,b]

theorem k111 (p : Pattern) : kernel p 1 1 1 = 32400^76 * (rankTwo p).aybx := by
  simp only [kernel,coeff111,rankTwo_aybx]

theorem k112 (p : Pattern) : kernel p 1 1 2 = 32400^76 * (rankTwo p).byy := by
  simp only [kernel,coeff112,rankTwo_byy]

def constant02 (m : ℤ) (A : ℕ) (u v w : ℤ) (p : Pattern) :=
  (32400:ℤ)^78 * 2025 * u + 2 * (32400:ℤ)^77 * (rankTwo p).y * (A*m+v) +
  (32400:ℤ)^76 * (2 * (rankTwo p).xy * m + (rankTwo p).yy * w)

def slope02 (m : ℤ) (p : Pattern) := -2 * (32400:ℤ)^77 * (rankTwo p).y * m

def constant11 (m : ℤ) (A : ℕ) (v w : ℤ) (p : Pattern) :=
  (32400:ℤ)^77 * (rankTwo p).b * (A*m+v) +
  (32400:ℤ)^76 * ((rankTwo p).aybx * m + (rankTwo p).byy * w)

def slope11 (m : ℤ) (p : Pattern) := -(32400:ℤ)^77 * (rankTwo p).b * m

def step02 (m : ℤ) (A : ℕ) (u v w : ℤ) := front (constant02 m A u v w) (slope02 m)
def step11 (m : ℤ) (A : ℕ) (v w : ℤ) := front (constant11 m A v w) (slope11 m)

def Reduces (hs : List ℕ) : Prop :=
  ∀ (g : Pattern → Cut → ℤ) (k : Pattern → ℤ),
    front (fun p => g p (0,0)) k = runSlots hs (0,0) (fun p v d => g p v + (d:ℤ)*k p)

theorem block02 {hs : List ℕ} (red : Reduces hs) {T : Moments} {m : ℤ}
    (tiny : Tiny T m) (A : ℕ) : block hs A T (0,0) 0 2 =
    step02 m A (T (0,0) 0 2) (T (0,0) 1 1) (T (0,0) 2 0) := by
  unfold block step02
  rw [red (fun p v => constant02 m A (T v 0 2) (T v 1 1) (T v 2 0) p) (slope02 m)]
  apply congrArg
  funext p v d
  rw [contract_02 tiny,k00,k011,k021,k022]
  simp only [constant02,slope02,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem block11 {hs : List ℕ} (red : Reduces hs) {T : Moments} {m : ℤ}
    (tiny : Tiny T m) (A : ℕ) : block hs A T (0,0) 1 1 =
    step11 m A (T (0,0) 1 1) (T (0,0) 2 0) := by
  unfold block step11
  rw [red (fun p v => constant11 m A (T v 1 1) (T v 2 0) p) (slope11 m)]
  apply congrArg
  funext p v d
  rw [contract_11 tiny,k101,k111,k112]
  simp only [constant11,slope11,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

end Quadratic
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
