import Uniform2754OrderedGapTiers
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
noncomputable section
set_option maxHeartbeats 3400000

/-- Cross multiplication avoids dividing by a zero at the end of a row. -/
def DecreasingRatio (v : ℕ → ℚ) := ∀ i j : ℕ, i ≤ j → v i * v (j+1) ≤ v (i+1) * v j

namespace DecreasingRatio
variable {v : ℕ → ℚ}

def bump (r : ℚ) (v : ℕ → ℚ) (d : ℕ) := v d + d*r*v (d-1)

theorem insert (h : DecreasingRatio v) (nn : ∀ i, 0 ≤ v i)
    {r : ℚ} (hr : 0 ≤ r) : DecreasingRatio (bump r v) := by
  intro i j ij
  rcases ij.eq_or_lt with e|lt
  · subst j;exact le_of_eq (mul_comm ..)
  have jj : j-1+1=j := by omega
  have a := h i (j-1) (by omega)
  rw [jj] at a
  have b : (i:ℚ)*(v (i-1)*v (j+1)) ≤ i*(v i*v j) := by
    by_cases hi : i=0
    · simp [hi]
    have e := h (i-1) j (by omega)
    rw [show i-1+1=i by omega] at e
    exact mul_le_mul_of_nonneg_left e (by positivity)
  have c : (i:ℚ)*(v (i-1)*v j) ≤ i*(v i*v (j-1)) := by
    by_cases hi : i=0
    · simp [hi]
    have e := h (i-1) (j-1) (by omega)
    rw [show i-1+1=i by omega,jj] at e
    exact mul_le_mul_of_nonneg_left e (by positivity)
  have ij' : (i:ℚ) ≤ j := by exact_mod_cast lt.le
  have f := mul_le_mul_of_nonneg_left a (show 0 ≤ j*r by positivity)
  have g := mul_le_mul_of_nonneg_left b hr
  have l := mul_le_mul_of_nonneg_left c (show 0 ≤ (j+1:ℚ)*r^2 by positivity)
  have m := mul_nonneg (sub_nonneg.mpr ij') (mul_nonneg (sq_nonneg r) (mul_nonneg (nn i) (nn (j-1))))
  simp only [bump,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  linarith only [h i j lt.le,f,g,l,m]

theorem coeff (n : ℕ) (f : ℕ → ℚ) (nn : ∀ i,0 ≤ f i) :
    DecreasingRatio (Envelope.coeff n f) := by
  induction n generalizing f with
  | zero =>
    intro i j _
    simp [Envelope.coeff]
  | succ n ih =>
    let g := fun i => f (i+1)
    have gn : ∀ i,0 ≤ g i := fun _ => nn _
    have e : Envelope.coeff (n+1) f = bump (f 0) (Envelope.coeff n g) := by
      funext d
      cases d with
      | zero => cases n <;> simp [Envelope.coeff,bump]
      | succ d => simp [Envelope.coeff,bump,g]
    rw [e]
    exact (ih g gn).insert (coeffNN n g gn) (nn 0)

theorem geometric (h : DecreasingRatio v) {x y : ℚ} (hy : 0 ≤ y) :
    DecreasingRatio (fun d => x*v d*y^d) := by
  intro i j ij
  simp only [pow_succ]
  have le := mul_le_mul_of_nonneg_left (h i j ij)
    (show 0 ≤ x^2*y^i*y^j*y by positivity)
  linarith only [le]

#print axioms coeff
end DecreasingRatio
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
