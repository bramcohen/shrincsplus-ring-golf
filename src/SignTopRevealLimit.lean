import SignTopMarkBounds
import SignTopDecodedLimit

/-! Statement and proofs; built by the lead before landing.

For one reveal state, the packed bytes of the revealed top mark at an index below 22 are below
2^121 times 131: they are the numeric value of the disclosed mark (`top_mark_bytes`), which is below
that bound (`Decoded.mark_limit`). -/
namespace Alias29.U2752.Signer.HT3Disclose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Scan
open Alias29.U2752.Top (Leaf)
open Uniform2752.Visit.HT3 (disclose3)
set_option autoImplicit false

variable {s : MachineState} {j : Nat} {lf : Leaf} {ds : List Nat}

theorem top_reveal_limit (src : Source s lf ds) (d : Decoded s ds) (shape : Shape lf) (hj : j < 22) :
    (OwnerCodec.bytes (Reveal.Top.value (Retained.selectedLeaf s) j s)).toNat < 2^121 * 131 := by
  rw [top_mark_bytes src d shape hj]
  exact d.mark_limit shape hj

#print axioms top_reveal_limit
end Alias29.U2752.Signer.HT3Disclose
