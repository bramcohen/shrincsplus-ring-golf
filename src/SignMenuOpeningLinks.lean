import SignMenuReturnedLinks
import SignMenuQuarterLinks

/-! Statement and proofs; built by the lead before landing.

The opening links of the menu. At a state `t` where the menu has returned, the tip `x17` is the
destination of the menu and the half chosen by the selector is the half record `k` of the owner
slice that the menu filled, the opening has both half children and both children of the selected
half as menu pointers. Preservation of the filled records up to the opening state is an explicit
hypothesis. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.Menu (Returned Bounds)
open Stores.Cached (Args Valid)

theorem PathWire.MenuLinks.of_returned {g : Args} {s s' t : MachineState} {o i k : Nat}
    (r : Returned g s t) (v : Valid g) (bnd : Bounds g s) (hx : t.getReg .x17 = g.dest)
    (ho : o < 64) (hi : i < 2) (hk : k < 25) (hn : ∀ j < 2, Signer.MenuMiss.nonce s' k j < 5)
    (f : Signer.MenuMiss.Filled o i k s' t)
    (sel : Reveal.Opening.half t = Signer.MenuMiss.half o i k) :
    PathWire.MenuLinks t where
  halves b := r.half_inMenu v bnd hx b
  quarters b := by
    rw [sel]
    exact quarter_inMenu ho hi hk hn f b

#print axioms PathWire.MenuLinks.of_returned
end Alias29.U2752.Signer.Scan
