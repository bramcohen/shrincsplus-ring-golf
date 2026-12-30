import Uniform2752InteriorBandRates
import Uniform2752InteriorBandRootFast

/-! Direct donor maxima and early site pairs. See InteriorDirectSlots2752.md. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandPrice (mx mx_eq)
set_option autoImplicit false

def zipMax : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => mx x y :: zipMax xs ys
  | _,_ => []

theorem zipMax_eq : zipMax = fun u v => (u.zip v).map fun p => max p.1 p.2 := by
  funext u v
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons x u ih =>
    cases v with
    | nil => rfl
    | cons y v => rw [zipMax,mx_eq,ih]; rfl

def donors : List (List Nat) → List Nat
  | [] => zero10
  | v :: vs => vs.foldl zipMax v

theorem donors_eq (v : List (List Nat)) : donors v = zmax v := by
  cases v
  · rfl
  · rw [donors,zipMax_eq]
    rfl

def earlyPair (K : Consts) (x y : Nat) :=
  let n := Nat.add (if Nat.beq x 0 then 0 else 1) (if Nat.beq y 0 then 0 else 1)
  let m := mx x y
  let a := (if n = 2 then [K.alpha/2,K.alpha/2] else [0,if n = 0 then 0 else K.alpha]) ++
    List.replicate 8 0
  (a,(cdiv (Nat.mul (Nat.mul m n) K.cost) K.unit,m))

theorem earlyPair_eq (K : Consts) (x y : Nat) :
    earlyPair K x y =
      let v := [x,y]
      let count := (v.filter (· ≠ 0)).length
      let a := (if count = 2 then [K.alpha/2,K.alpha/2] else [0,if count = 0 then 0 else K.alpha]) ++
        List.replicate 8 0
      (a,(cdiv (vmax v * count * K.cost) K.unit,vmax v)) := by
  have h : Nat.add (if Nat.beq x 0 then 0 else 1) (if Nat.beq y 0 then 0 else 1) =
      ([x,y].filter (· ≠ 0)).length := by
    by_cases a : x = 0 <;> by_cases b : y = 0 <;> simp [Nat.beq_eq,a,b] <;> rfl
  simp only [earlyPair,h,mx_eq,vmax,List.foldl_cons,List.foldl_nil,Nat.zero_max]
  rfl

#print axioms donors_eq
#print axioms earlyPair_eq
end Uniform2752InteriorBandRates
