import SignLogCapBuilder2752
import SignUpperCounts
import SignMenuRouteFrame

/-! See docs/reduction/SignLogCapTables2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan (allCounts CountCell)
open Signer.Scan.Attached (Layer Handoff)
open Signer.Scan.Attached.Route (Report)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000

abbrev HasCounts (s : MachineState) := allCounts (Signer.Scan.Bitmap.mem s)

def CountedRun (h : Hash) (A : Word → Prop) (p : Place) (l : Layer)
    (s : MachineState) : Prop :=
  ∃ t, Report A p l s t ∧ HasCounts t ∧
    FixedSegment SignerLog.image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492)

theorem carry_handoff {s t : MachineState} {l : Layer} {r k : ℕ}
    {pairs : Signer.Scan.Lower.Pairs} (d : Handoff l r k pairs s t) (ok : HasCounts s) :
    HasCounts t := by
  have frame := Signer.Scan.Attached.Route.Frame.handoff (A := CountCell)
    (fun x hx => .inl ⟨hx.bounds.1,by have := hx.bounds; omega⟩) d
  exact allCounts.preserve ok fun x hx => frame x (.inr (.inr (.inl hx)))

#print axioms carry_handoff
end Alias29.U2752.LogCap
