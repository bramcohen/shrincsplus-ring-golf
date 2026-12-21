import Uniform2754IncompleteD1FastKernel
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Compute all tentative destination fields with a common rounded
reciprocal. The subsequent exact check certifies the result independently
of the chosen precision. -/
def estimate (q n shift x : ℕ) : ℕ :=
  let count := n*(2*q+1)
  let z := ((x * makeKernel 704 q q) >>> (q*704)) &&& rowMask 704 q n
  let d := q.factorial
  let bits := d.log2 + 32
  let reciprocal := ((1 <<< bits)+d-1)/d
  let places := bits+shift
  let unit := ones 704 count
  ((z * reciprocal + unit * ((1 <<< places)-1)) >>> places) &&&
    (unit * ((1 <<< 384)-1))

def checkEstimate (q n shift x : ℕ) :=
  fastRows q n (2^shift) x (estimate q n shift x)

theorem estimateLe {q n shift x : ℕ} (hq : q ≤ 28) (hd : shift ≤ 176)
    (ok : checkEstimate q n shift x = true) {i j : ℕ} (hi : i < n) (hj : j ≤ q) :
    strictThin q (mass q (field 704 q x i)) j ≤
      2^shift * mass q (field 704 q (estimate q n shift x) i) j :=
  fastRowsLe hq (Nat.pow_le_pow_right (by decide) hd) ok hi hj

#print axioms estimateLe
end Uniform2754.SideEval.Wide.Thinning
