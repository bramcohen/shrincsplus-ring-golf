import SignUpperSplit
import SignHalfUpper2752

/-! At each upper split, execute the shared half subroutine on both
sides of the chosen block. All count tables survive the digit stores. -/
namespace Alias29.U2752.Signer.UpperDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OfferUpper (Level)
open OfferZero (program pair)
open Uniform2752.CountScreen (newNX)
set_option autoImplicit false

variable {s t : MachineState} {l k : Level} {r : Nat}

theorem bound (small : r < newNX l.idx) : 3070 + 20*(selected l r).1 ≤ 11750 := by
  have j := (selected_spec small).1
  have hi : total l ≤ 434 := by cases l <;> decide
  omega

theorem Filled.table (result : Filled l s t) (tab : Table k s) : Table k t := by
  constructor
  · intro n hn i hi
    have lim : limit (base k) ≤ 435 := by cases k <;> decide
    have hb : base k ≤ 0x28000 := by cases k <;> decide
    rw [result.mem _ (.inl (by rw [ptr_nat hb hn (by omega)]; omega))]
    exact tab.ordinary n hn i hi
  · intro eq i hi
    have hb := (geometry k).2.2.2.2.1
    have lim := (geometry k).1
    rw [result.mem _ (.inl (by rw [ptr_nat hb (by decide) (by omega)]; omega))]
    exact tab.narrow eq i hi

/-- From the two row pointers and the input rank to the actual screen entry. -/
theorem run (l : Level) (pc : s.pc = l.splitPC) (tab : Table l s)
    (x8 : s.getReg .x8 = l.left) (x9 : s.getReg .x9 = l.right) (v : pair s = r)
    (small : r < newNX l.idx) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 3070 + 20*(selected l r).1 ∧
      Filled l s t ∧ Output l t r :=
  decoded HalfUpper.decode l pc tab x8 x9 v small

end Alias29.U2752.Signer.UpperDecode
