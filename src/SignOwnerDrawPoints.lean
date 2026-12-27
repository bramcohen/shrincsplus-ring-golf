import SignOwnerSecondPoints
import SignMenuAfterPair
import SignOwnerComparison

/-! Statement and proofs; built by the lead before landing.

The comparison of the first pair and the draw that follows it write only inside the packet range
`0x101000` to `0x103000`. The link word of a half of the menu of an owner lies below that range, so
the preserved quarter pointers of the half survive both steps. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem Compared.points {h : Height} {s t : MachineState} (a : Compared h s t)
    {o i k : Nat} {x y : Word} (ho : o < 64) (hi : i < 2) (hk : k < 25)
    (p : MenuMiss.Points o i k s x y) : MenuMiss.Points o i k t x y :=
  p.keep_away ho hi hk a.outside

end Alias29.U2752.Signer.Scan.Stores.Owner

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores
open Owner (Height)
set_option autoImplicit false

theorem Draw.points {h : Height} {s t : MachineState} (a : Draw h s t)
    {o i k : Nat} {x y : Word} (ho : o < 64) (hi : i < 2) (hk : k < 25)
    (p : Signer.MenuMiss.Points o i k s x y) : Signer.MenuMiss.Points o i k t x y :=
  p.keep_away ho hi hk a.outside

#print axioms Draw.points
end Alias29.U2752.Signer.Scan.Attached.Route
