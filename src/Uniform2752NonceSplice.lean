import Uniform2752NonceFlat

/-! Prefix averages by a finite involution. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → Word

def splice (i : ℕ) (x y : Row n) : Row n :=
  fun j => if j.val < i then x j else y j

def flipAt (i : ℕ) (x y : Row n) : Row n :=
  fun j => if j.val = i then y j else x j

def switchAt (i : ℕ) (s : Row n × Row n) : Row n × Row n :=
  (flipAt i s.1 s.2,flipAt i s.2 s.1)

theorem twiceAt (i : ℕ) : Function.Involutive (switchAt (n := n) i) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext j <;> by_cases e : j.val = i <;> simp [switchAt,flipAt,e]

theorem beforeAt (i : ℕ) (x y z : Row n) :
    splice i (flipAt i x y) z = splice i x z := by
  funext j
  by_cases e : j.val = i
  · simp [splice,e]
  · simp [splice,flipAt,e]

theorem afterAt (i : ℕ) (x y : Row n) :
    splice (i+1) (flipAt i x y) (flipAt i y x) = splice i x y := by
  funext j
  unfold splice flipAt
  split_ifs <;> first | rfl | omega

variable (F : Row n → ℝ)

def mean (i : ℕ) (x : Row n) :=
  (∑ y : Row n, F (splice i x y)) / Fintype.card (Row n)

def average := (∑ y, F y) / Fintype.card (Row n)

theorem startMean (x : Row n) : mean F 0 x = average F := by
  have e (y : Row n) : splice 0 x y = y := by funext j; simp [splice]
  simp only [mean,average,e]

theorem endMean (x : Row n) : mean F n x = F x := by
  have e (y : Row n) : splice n x y = x := by funext j; simp [splice,j.isLt]
  have pos : (Fintype.card (Row n) : ℝ) ≠ 0 := by positivity
  simp only [mean,e,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem weighted (i : ℕ) (g : ℝ → ℝ) :
    (∑ x, g (mean F i x) * mean F (i+1) x) = ∑ x, g (mean F i x) * mean F i x := by
  let e : Equiv.Perm (Row n × Row n) := ⟨switchAt i,switchAt i,twiceAt i,twiceAt i⟩
  have eq : (∑ s : Row n × Row n, g (mean F i s.1) * F (splice (i+1) s.1 s.2)) =
      ∑ s : Row n × Row n, g (mean F i s.1) * F (splice i s.1 s.2) := by
    symm
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨x,y⟩
    change g (mean F i x) * F (splice i x y) =
      g (mean F i (flipAt i x y)) * F (splice (i+1) (flipAt i x y) (flipAt i y x))
    simp only [afterAt,mean,beforeAt]
  simp only [Fintype.sum_prod_type,← mul_sum] at eq
  simp only [mean,← mul_div_assoc,← sum_div]
  exact congrArg (fun r : ℝ => r / Fintype.card (Row n)) eq

theorem centered (i : ℕ) (a : ℝ) :
    (∑ x, Real.exp (scale * (mean F i x - a)) *
      (scale * (mean F (i+1) x - a) - scale * (mean F i x - a))) = 0 := by
  let g := fun r => Real.exp (scale * (r - a)) * scale
  have eq (x : Row n) :
      Real.exp (scale * (mean F i x - a)) *
        (scale * (mean F (i+1) x - a) - scale * (mean F i x - a)) =
      g (mean F i x) * mean F (i+1) x - g (mean F i x) * mean F i x := by
    unfold g
    ring
  simp_rw [eq]
  rw [sum_sub_distrib,weighted F i g,sub_self]

#print axioms twiceAt
#print axioms beforeAt
#print axioms afterAt
#print axioms startMean
#print axioms endMean
#print axioms weighted
#print axioms centered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
