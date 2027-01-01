import ReaderInstalledSelectedResult2752

/-! Entry 54 (census 9.4.1): exact residue comparison of successful layer results.
See docs/reduction/SelectedResidue2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.KeygenPath (queryTrace)
open Attached (Layer lower)
open Attached.Route (row)
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (AddressStages)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
open scoped Classical
noncomputable section

variable {x y : Paid} {l : Layer} {b c t v : MachineState}
    {a d e f : Lower.Pairs} {qs rs : List Query}

theorem Ready2752.SelectedDigest.checked
    (bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs)
    (by' : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) c e rs)
    (cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p v f rs) :
    (result x l).2 = (result y l).2 ↔
      Lower.label (lower l) (row x.p l) d t % Lower.divisor (lower l) =
      Lower.label (lower l) (row y.p l) f v % Lower.divisor (lower l) := by
  rw [selectedResult bx cx, selectedResult by' cy,
    path_target cx.finish.2.2, path_target cy.finish.2.2]
  exact ⟨congrArg Prod.snd, congrArg (Prod.mk true)⟩

#print axioms Ready2752.SelectedDigest.checked
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
