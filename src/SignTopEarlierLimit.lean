import SignTopRevealLimit
import SignHeadEarlier

/-! Statement and proofs; built by the lead before landing.

The source inequality of `earlier_of_bounds` at the layer `.ht2`: for a reveal state `pr.two.first` with
a source, a decoded reveal and a shape, the packed bytes of the mark value at every index of the layer
are below 2^121 times 131. At `.ht2` the count is 22 and the first state of the lower layer is
`pr.two.first`, so this is `top_reveal_limit` itself. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open Alias29.U2752.Top (Leaf)
set_option autoImplicit false

variable {old d s : MachineState} {p : Place} {pr : Prior p d s} {lf : Leaf} {ds : List Nat}

theorem ht2_earlier_limit (src : HT3Disclose.Source pr.two.first lf ds)
    (dec : HT3Disclose.Decoded pr.two.first ds) (shape : HT3Disclose.Shape lf)
    (j : Nat) (hj : j < Attached.count .ht2) :
    (OwnerCodec.bytes (markValue .ht2 (pr.first (lower .ht2)) j)).toNat < 2^121 * 131 :=
  HT3Disclose.top_reveal_limit src dec shape hj

#print axioms ht2_earlier_limit
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
