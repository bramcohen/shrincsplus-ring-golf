import RankProductScan

/-! §3.4. Place two concrete tables in RAM and check the encoded scan.
For target three the bucket sizes before the default are 0,
3*(2^63+1), and 2^63. These are test rows, independent of any image. -/

namespace Alias29.U2752.RankProduct.Example
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank.WordScan
set_option autoImplicit false
set_option maxRecDepth 4000

def first : Nat → W
  | 0 => 0
  | 1 => 0x8000000000000001
  | 2 => 0x8000000000000000
  | _ => 1

def second : Nat → W
  | 0 => 5
  | 2 => 3
  | _ => 1

def row (f : Nat → W) : Table := Vector.ofFn fun i => f i.val
def image : Image := ⟨code,[]⟩

def input (v : W) (z : Wide) : MachineState where
  pc := 0x1000
  regs
    | .x6 => BitVec.ofNat 64 (8*v.toNat)
    | .x8 => 0x2000
    | .x9 => 0x3000
    | .x10 => lo z
    | .x11 => hi z
    | _ => 0
  mem w :=
    if w.toNat < 0x3000 then first ((w.toNat - 0x2000)/8)
    else second ((w.toNat - 0x3000)/8)

theorem stored (v : W) (z : Wide) :
    Tables (input v z) 0x2000 0x3000 (row first) (row second) := by
  refine ⟨rfl,rfl,⟨by decide, by decide, ?_⟩,⟨by decide, by decide, ?_⟩⟩
  all_goals
    intro i h
    simp only [MachineState.getMem,input,ptr,row,Vector.getElem_ofFn]
    rw [bv_ofNat_toNat_of_lt (by omega)]
  · rw [if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg (by omega)]
    congr 1
    omega

def Pass (v : W) (z : Wide) (i : W) (rest : Wide) (d : W) (steps price : Nat) : Prop :=
  ∃ t, Steps image (input v z) steps price t ∧
    Output (input v z) t v (row second) (i,rest) ∧ t.getReg .x12 = d

private theorem test {v : W} {z : Wide} {i : W} {rest : Wide} {d : W} {steps price : Nat}
    (small : v.toNat < 436) (eq : choose (row first) (row second) v z = (i,rest))
    (div : lookup (row second) (v-i) = d)
    (num : instructions v i = steps) (cost : cycles v i = price) :
    Pass v z i rest d steps price := by
  obtain ⟨t,walk,out,_,_⟩ :=
    RankProduct.run (CodeAt.self code (by decide)) (stored v z) small rfl rfl rfl
  rw [eq] at walk out
  exact ⟨t, num ▸ cost ▸ walk, out, out.divisor.trans div⟩

/-- The zero target never multiplies. The right count is still loaded. -/
theorem zero : Pass 0 3 0 3 5 9 9 := by
  apply test <;> decide +kernel

/-- Skip an empty bucket and stop one rank before the first boundary. -/
theorem below : Pass 3 0x18000000000000002 1 0x18000000000000002 3 27 39 := by
  apply test <;> decide +kernel

/-- At equality the next nonempty bucket starts at residual zero. -/
theorem equal : Pass 3 0x18000000000000003 2 0 1 39 57 := by
  apply test <;> decide +kernel

/-- A low-word borrow leaves a nonzero residual in the third bucket. -/
theorem borrow : Pass 3 0x20000000000000001 2 0x7ffffffffffffffe 1 39 57 := by
  apply test <;> decide +kernel

theorem last : Pass 3 0x20000000000000003 3 0 5 45 63 := by
  apply test <;> decide +kernel

#print axioms stored
#print axioms zero
#print axioms below
#print axioms equal
#print axioms borrow
#print axioms last
end Alias29.U2752.RankProduct.Example
