import HT3DiscloseRecords
import SignOwnerFields

/-! Statement and proofs; built by the lead before landing.

For one reveal state, the packed bytes of the revealed top mark at an index below 22 are the numeric
value of the mark of the disclosed list: the revealed record is the record of the disclosed node, and
the three words of a record join to the node. -/
namespace Alias29.U2752.Signer.HT3Disclose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Scan
open Alias29.U2752.Top (Leaf)
open Uniform2752.Visit.HT3 (disclose3)
set_option autoImplicit false

variable {s : MachineState} {i : Nat} {lf : Leaf} {ds : List Nat}

theorem top_mark_bytes (src : Source s lf ds) (d : Decoded s ds) (shape : Shape lf) (hi : i < 22) :
    (OwnerCodec.bytes (Reveal.Top.value (Retained.selectedLeaf s) i s)).toNat =
      ((disclose3 lf ds).getD i 0).toNat := by
  rw [src.value d shape hi]
  exact joined _

#print axioms top_mark_bytes
end Alias29.U2752.Signer.HT3Disclose
