import Uniform2754IncompleteKronecker

/-! Encode two-variable reuse polynomials by integer evaluation.
The inner digits count later reuse. The outer digits count current reuse.
Two evaluations at 1 certify that neither kind of digit carries. -/
namespace Uniform2754.CarrierPacked
open Polynomial IncompleteKronecker
noncomputable section

abbrev Bi := Polynomial (Polynomial ℕ)

def line (P : Bi) (y : ℕ) := P.map (evalRingHom y)
def atXY (P : Bi) (x y : ℕ) := (line P y).eval x

theorem line_coeff (P : Bi) (y i : ℕ) :
    (line P y).coeff i = (P.coeff i).eval y := by
  rw [line,coeff_map]
  rfl

def digit (B L v i j : ℕ) := (v / (B^L)^i % (B^L)) / B^j % B

theorem decode (P : Bi) (B L : ℕ)
    (inner : atXY P 1 1 < B) (outer : atXY P 1 B < B^L) (i j : ℕ) :
    digit B L (atXY P (B^L) B) i j = (P.coeff i).coeff j := by
  have b : (P.coeff i).eval 1 < B := by
    rw [← line_coeff]
    exact lt_of_le_of_lt (coeff_le_eval_one _ _) inner
  unfold digit atXY
  rw [kron_decode _ _ outer,line_coeff,kron_decode _ _ b]

/-- Clear the denominator 3 once per noncenter. -/
def moments (a b c d : ℕ) : Bi :=
  let x : Bi := X
  let y : Bi := C X
  (3+3*y)^a * (3+3*x+3*y)^b * (3+3*x+y)^c * (3+x+y)^d

def packed (a b c d x y : ℕ) :=
  (3+3*y)^a * (3+3*x+3*y)^b * (3+3*x+y)^c * (3+x+y)^d

theorem eval_moments (a b c d x y : ℕ) :
    atXY (moments a b c d) x y = packed a b c d x y := by
  simp [atXY,line,moments,packed]

theorem decode_moments (a b c d B L : ℕ)
    (inner : packed a b c d 1 1 < B) (outer : packed a b c d 1 B < B^L) (i j : ℕ) :
    digit B L (packed a b c d (B^L) B) i j = ((moments a b c d).coeff i).coeff j := by
  rw [← eval_moments]
  apply decode
  · rwa [eval_moments]
  · rwa [eval_moments]

#print axioms decode_moments
end
end Uniform2754.CarrierPacked
