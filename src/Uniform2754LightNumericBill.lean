import Uniform2754LightOriginPackedFold
import Uniform2754LightRowPlan

/-! UNTESTED. The width weights are supplied as numerator and denominator.
Only interior numerators depend on the choice of prefix evaluator. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRowPlan Uniform2754.LightRootRead Uniform2754.LightOriginFold

def stage (b : Nat) : Nat × Nat :=
  if b < 7 then (4000 * 1000^(6-b), 3999 * 999^(6-b)) else (1,1)

def charge (x w : Nat × Nat) (b : Nat) :=
  let s := stage b
  let d := x.2*w.2*s.2
  (x.1*w.1*s.1*10^15 + d - 1) / d

def factor (q R : Nat) := 8 * R^(q+1) * (2^164 * (2^24)^q)

structure Inputs where
  width : Fin 3 → Nat
  rate : Fin 3 → Nat → Nat
  radix16 : Nat → Nat
  weight : Fin 3 → Nat × Nat
  base : Fin 3 → Nat → Nat → Nat
  hits : Fin 3 → Nat → Nat
  amount : Nat → Fin 3 → Nat

def ratio (P : Packed) (q : Nat) (A : Inputs) (b : Nat) (i : Fin 3) :=
  if b = 0 then
    (packedFold P q (A.width i) (A.radix16 0) (A.base i) (A.hits i),
      (A.width i)^q * factor q (A.radix16 0))
  else
    (A.amount b i, if b = 7 then 2^(192+144)
      else 2^192 * ((A.rate i b)^q * factor q (A.radix16 b)))

def rows (P : Packed) (q : Nat) (A : Inputs) : Rows :=
  fun b i => charge (ratio P q A b i) (A.weight i) b

def budget (P : Packed) (data : Nat → Inputs) :=
  check (fun q => rows P q (data q))

#print axioms budget
end Uniform2754.LightNumericBill
