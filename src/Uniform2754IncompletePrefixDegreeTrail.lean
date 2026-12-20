import Uniform2754IncompletePrefixOutlinePrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def degreeTrail (B : Spot → ℚ) (f : ℕ → ℚ) : List Spot → ℕ → ℚ
  | [], i => f i
  | z::l, i => degreeTrail B f l (i+1) + B z * degreeTrail B f l i

theorem degreeTrailNN {B : Spot → ℚ} {f : ℕ → ℚ} (hb : ∀ z, 0 ≤ B z)
    (hf : ∀ i, 0 ≤ f i) (l : List Spot) (i : ℕ) : 0 ≤ degreeTrail B f l i := by
  induction l generalizing i with
  | nil => exact hf _
  | cons z l ih => exact add_nonneg (ih _) (mul_nonneg (hb z) (ih _))

def targetDegree (e i : ℕ) : ℚ := if i = e then 1 else 0

theorem targetNN (e i : ℕ) : 0 ≤ targetDegree e i := by
  unfold targetDegree
  split <;> norm_num

theorem reuseTrail {B : Spot → ℚ} (hb : ∀ z, 0 ≤ B z) (c d e : ℕ)
    (l : List Spot) (r i : ℕ) (eq : d+r = l.length+c+i) :
    SheetMass.reuse B (degreeBasis c d e) l r ≤ degreeTrail B (targetDegree e) l i := by
  induction l generalizing r i with
  | nil =>
    simp only [List.length_nil] at eq
    simp only [SheetMass.reuse,degreeBasis,degreeTrail,targetDegree,
      show d+r = e+c ↔ i = e by omega,le_refl]
  | cons z l ih =>
    rw [List.length_cons] at eq
    rw [SheetMass.reuse,degreeTrail]
    refine add_le_add (ih r (i+1) (by omega)) ?_
    split
    · rw [zero_mul]
      exact mul_nonneg (hb z) (degreeTrailNN hb (targetNN e) l i)
    exact mul_le_mul_of_nonneg_left (ih (r-1) i (by omega)) (hb z)

#print axioms reuseTrail
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
