import Uniform2752NonceArrayTail
import Uniform2752ReaderRiskStages
import Uniform2752ReaderRiskFirst

/-! Count the ordered comparisons and union the exceptional row tests. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

open Short2755.Primary.RootGame.FitsCert (P Branch Tail)
open MenuRisk (Width)
open Physical (owners owner_cases)

def width (p : P) : Width :=
  if owners p = 16 then .w16 else if owners p = 32 then .w32 else .w64

theorem ownerCount (p : P) : (width p).owners = owners p := by
  rcases owner_cases p with e | e | e <;> simp [width,e,Width.owners]

abbrev Index := Σ p : P, (width p).Test × Alphabet × Alphabet

theorem cardIndex : Fintype.card Index ≤ 2^320 := by
  unfold Index
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : P, 119808 * ((131 * 2^121) * (131 * 2^121)) := by
      refine sum_le_sum fun p _ => ?_
      simp only [Fintype.card_prod,Width.tests,Alphabet,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (width p).budget_le
    _ ≤ 2^320 := by
      rw [sum_const,card_univ,smul_eq_mul]
      simp only [P,Branch,Tail,Fintype.card_prod,Fintype.card_fin]
      decide +kernel

variable {Z T : Type} [Fintype Z] [Fintype T] [DecidableEq T]
abbrev Catalog (Z T : Type) [Fintype Z] [DecidableEq T] := Index → Option (Comparison Z T)
variable (c : Catalog Z T)

def flagged (j : Index) (z : Z) : Prop := ∃ d, c j = some d ∧ d.fail z
def bad (z : Z) : Prop := ∃ j, flagged c j z

theorem catalogRare : (∑ z, ind (bad c z)) ≤ (Fintype.card Z : ℚ) / 2^1500 := by
  refine rare (bad c) (flagged c) cardIndex (fun _ h => h) ?_
  intro j
  cases h : c j with
  | none =>
    have off (z : Z) : ¬ flagged c j z := by simp [flagged,h]
    have zero (z : Z) : ind (flagged c j z) = 0 := by simp [ind,off z]
    simp only [zero,sum_const_zero]
    unfold testFee
    positivity
  | some d =>
    have eq (z : Z) : flagged c j z ↔ d.fail z := by simp [flagged,h]
    simp only [eq]
    exact d.price

theorem below {z : Z} (ok : ¬ bad c z) {j : Index} {d : Comparison Z T} (atJ : c j = some d) :
    offDiag (d.weight false z) (d.weight true z) (rowMap (d.read z)) ≤ fee :=
  le_of_not_gt (fun high => ok ⟨j,d,atJ,high⟩)

#print axioms ownerCount
#print axioms cardIndex
#print axioms catalogRare
#print axioms below
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
