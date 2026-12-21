import Uniform2754IncompleteD1UpperScale

namespace Uniform2754.D1.Fresh
open Finset
set_option Elab.async false

def classPairs (q : ℕ) := (range (q+1) ×ˢ range 4).filter (fun z => z.2 ≤ z.1)

def foldNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => foldNat f n + f n

theorem foldNatSum (f : ℕ → ℕ) (n : ℕ) :
    foldNat f n = ∑ c ∈ range n, f c := by
  induction n with
  | zero => simp [foldNat]
  | succ n ih => rw [foldNat,ih,sum_range_succ]

def classFold (q : ℕ) (f : ℕ × ℕ → ℕ) :=
  foldNat (fun c => foldNat (fun h => if h ≤ c then f (c,h) else 0) 4) (q+1)

theorem classFoldEq (q : ℕ) (f : ℕ × ℕ → ℕ) :
    (∑ z ∈ classPairs q, f z) = classFold q f := by
  rw [classPairs,sum_filter,sum_product]
  simp only [classFold,foldNatSum]

def singleFold (q : ℕ) (f : ℕ × ℕ → ℕ) :=
  foldNat (fun c => f (c+1,1)) q

theorem singleFoldEq (q : ℕ) (f : ℕ × ℕ → ℕ) (support : ∀ c h, h ≠ 1 → f (c,h) = 0) :
    (∑ z ∈ classPairs q, f z) = singleFold q f := by
  rw [classFoldEq]
  unfold classFold singleFold
  induction q with
  | zero => simp [foldNat,support]
  | succ q ih =>
    rw [foldNat,ih]
    conv => rhs; rw [foldNat]
    simp [foldNat,support]

#print axioms classFoldEq
#print axioms singleFoldEq
end Uniform2754.D1.Fresh
