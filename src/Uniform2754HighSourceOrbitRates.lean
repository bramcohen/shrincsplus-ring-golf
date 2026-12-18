import Uniform2754HighSourceOrbitColumn
import Uniform2754HighSourceThreeRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable (s : Shape) (k : Fin 3) (i : ℕ) (y : Ticket)

theorem initialMass (early : i<8) :
    2*prior (tight s (firstFrame k y i) k (i+1)) ≤ threeRate k i ^ 3 := by
  let P := tight s (firstFrame k y i) k (i+1)
  have A : probability P.A ≤ threeRate k i :=
    tileRate k y i early (s.a,0) (by cases s <;> decide) (by cases s <;> decide)
      (by cases s <;> decide)
  have B : probability P.B ≤ threeRate k i :=
    tileRate k y i early (1,1) (by decide) (by decide) (by decide)
  have C : 2*probability P.C ≤ threeRate k i :=
    (half s k i (by omega) (firstFrame k y i)).le.trans
      (tileRate k y i early (s.b,size s.b) (by cases s <;> decide)
        (by cases s <;> decide) le_rfl)
  have u := (probNN P.A).trans A
  calc
    _ = probability P.A * probability P.B * (2*probability P.C) := by
      change 2*(probability P.A*probability P.B*probability P.C)=_
      ring
    _ ≤ threeRate k i * threeRate k i * threeRate k i :=
      mul_le_mul (mul_le_mul A B (probNN _) u) C (mul_nonneg (by norm_num) (probNN _))
        (mul_nonneg u u)
    _ = _ := by ring

theorem branchFees (early : i<8) {r a b q : ℚ}
    (split : r≤a+b) (lo : 0≤a) (hi : 0≤b)
    (first : threeRate k i ^ 3*a≤q) (second : threeRate k i ^ 3*b≤q) :
    prior (tight s (firstFrame k y i) k (i+1))*r ≤ q := by
  have h := initialMass s k i y early
  let p := prior (tight s (firstFrame k y i) k (i+1))
  have u : 0 ≤ p := positive _
  have v : 2*p*r ≤ threeRate k i ^ 3*(a+b) :=
    (mul_le_mul_of_nonneg_left split (mul_nonneg (by norm_num) u) : 2*p*r ≤ 2*p*(a+b)).trans
      (mul_le_mul_of_nonneg_right h (add_nonneg lo hi))
  change p*r ≤ q
  linarith only [v,first,second]
#print axioms initialMass
#print axioms branchFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
