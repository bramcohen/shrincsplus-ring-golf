import HT3DiscloseDigits

/-! Statement and proofs; built by the lead before landing.

The disclosed marks of a decoded reveal are below 2^121 times 131: the bound of the shape, with the
factors in the other order. -/
namespace Alias29.U2752.Signer.HT3Disclose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Scan
open Alias29.U2752.Top (Leaf)
open Uniform2752.Visit.HT3 (disclose3)
set_option autoImplicit false

variable {s : MachineState} {j : Nat} {lf : Leaf} {ds : List Nat}

theorem Decoded.mark_limit (d : Decoded s ds) (shape : Shape lf) (hj : j < 22) :
    ((disclose3 lf ds).getD j 0).toNat < 2^121 * 131 := by
  rw [Nat.mul_comm (2^121) 131]
  exact d.small shape hj

#print axioms Decoded.mark_limit
end Alias29.U2752.Signer.HT3Disclose
