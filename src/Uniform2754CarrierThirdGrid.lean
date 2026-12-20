import Uniform2754CarrierGuardBits

/-! Decode a whole day-24 moment grid. The coefficient c includes the
restored factorial and the common power of three. The outer degree is
the t exponent and the inner degree is the s exponent. -/
namespace Uniform2754.CarrierThird
open Polynomial CarrierPacked
noncomputable section

structure Piece where
  a : ℕ
  x : ℕ
  j : ℕ
  y : ℕ
  c : ℕ

def Piece.poly (u : Piece) : Bi :=
  let t : Bi := X
  let s : Bi := C X
  C (C u.c) * (1+t)^u.a * (1+s+t)^u.x * s^u.j * (3+s+t)^u.y

def Piece.value (u : Piece) (s t : ℕ) :=
  u.c * (1+t)^u.a * (1+s+t)^u.x * s^u.j * (3+s+t)^u.y

def result (us : List Piece) (s t : ℕ) :=
  (us.map fun u => u.value s t).sum

theorem evaluate (us : List Piece) (s t : ℕ) :
    atXY (us.map Piece.poly).sum t s = result us s t := by
  induction us with
  | nil => simp [atXY,line,result]
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,result,List.map_cons,List.sum_cons,← show
      atXY (us.map Piece.poly).sum t s = (us.map fun v => v.value s t).sum from ih]
    simp [atXY,line,Piece.poly,Piece.value]

theorem checked_grid {b L n : ℕ} {us : List Piece} {cap : ℕ → ℕ}
    (small : result us 1 1 < base b)
    (outer : result us (base b) 1 < base b ^ L)
    (test : ∀ i, i < n → result us (base b) (base b ^ L) / base b ^ i % base b ≤ cap i)
    (s t : ℕ) (hs : s < L) (hi : L*t+s < n) :
    ((us.map Piece.poly).sum.coeff t).coeff s ≤ cap (L*t+s) := by
  rw [← evaluate] at small outer
  rw [← decode _ _ _ small outer,digit_eq _ _ _ _ _ hs,evaluate]
  exact test _ hi

#print axioms checked_grid
end
end Uniform2754.CarrierThird
