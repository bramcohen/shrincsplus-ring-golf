import Uniform2754IncompleteD1ScatterCheck

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (guard)
namespace Scatter

private def selectors : ℕ → Scatter
  | 0 => ⟨5,0,1,2⟩
  | 1 => ⟨10,1,0,1⟩
  | _ => ⟨3,0,0,1⟩

private def destinations : ℕ → List ℕ
  | 0 => [1,1,0]
  | 1 => [0,1]
  | 2 => [3,3]
  | _ => [2]

theorem exampleRead (x : ℕ) (hx : guard 8 4 4 x = true) (d : ℕ) :
    digit 8 d (packed 8 4 3 selectors x) =
      ∑ j ∈ range 4, (destinations j).count d * digit 8 j x :=
  checkedRead (b:=4) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) hx (by decide +kernel) d

example : packed 8 4 3 selectors 0x0b070503 = 0x0e0b0b08 := by decide +kernel
example : guard 8 4 4 0x0b070503 = true := by decide +kernel
example : guard 8 4 4 0x0b07ff03 = false := by decide +kernel
example : check 4 3 selectors (fun j => if j = 0 then [1,0] else destinations j) 4 = false := by
  decide +kernel

#print axioms exampleRead
end Scatter
end Uniform2754.D1.Fresh
