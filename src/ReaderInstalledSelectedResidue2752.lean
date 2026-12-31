import ReaderInstalledSelectedResult2752

/-! See SelectedResidue2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer lower)
open Attached.Route (row)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
open scoped Classical

variable {x y : Paid} {l : Layer} {b c t v : MachineState}
    {a d e f : Lower.Pairs} {qs rs : List Query}

theorem selectedResidue
    (bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs)
    (by' : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) c e rs)
    (cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p v f rs) :
    (result x l).2 = (result y l).2 ↔
      Lower.label (lower l) (row x.p l) d t % Lower.divisor (lower l) =
      Lower.label (lower l) (row y.p l) f v % Lower.divisor (lower l) := by
  rw [selectedResult bx cx, selectedResult by' cy,
    path_target cx.finish.2.2, path_target cy.finish.2.2]
  constructor
  · exact fun eq => congrArg Prod.snd eq
  · exact fun eq => congrArg (Prod.mk true) eq

theorem selectedWords
    (bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs)
    (by' : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) c e rs)
    (cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p v f rs)
    (lo : t.getMem (Lower.sibling (lower l) (row x.p l) 0 d) =
          v.getMem (Lower.sibling (lower l) (row y.p l) 0 f))
    (hi : t.getMem (Lower.sibling (lower l) (row x.p l) 0 d + 8) =
          v.getMem (Lower.sibling (lower l) (row y.p l) 0 f + 8)) :
    (result x l).2 = (result y l).2 := by
  apply (selectedResidue bx cx by' cy).mpr
  dsimp only [Lower.label]
  rw [lo,hi]

#print axioms selectedResidue
#print axioms selectedWords
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
