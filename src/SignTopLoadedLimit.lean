import SignTopEarlierLimit
import HT3DiscloseBank

/-! Statement and proofs; built by the lead before landing.

The ht2 source inequality of `earlier_of_bounds` from the loaded reveal: the bank of the loaded
reveal with the kept selections and the decoded reveal give the source of the first state, and
`ht2_earlier_limit` finishes. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open Alias29.U2752.Top (Leaf)
set_option autoImplicit false

variable {d s t : MachineState} {p : Place} {pr : Prior p d s} {lf : Leaf} {ds : List Nat}

theorem ht2_loaded_limit
    (bank : HT3Disclose.Loaded t (Retained.selectedLeaf pr.two.first) lf)
    (kept : Retained.SelectionsKept t pr.two.first)
    (dec : HT3Disclose.Decoded pr.two.first ds) (shape : HT3Disclose.Shape lf)
    (j : Nat) (hj : j < Attached.count .ht2) :
    (OwnerCodec.bytes (markValue .ht2 (pr.first (lower .ht2)) j)).toNat < 2^121 * 131 :=
  ht2_earlier_limit (pr := pr) (bank.selected kept dec) dec shape j hj

#print axioms ht2_loaded_limit
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
