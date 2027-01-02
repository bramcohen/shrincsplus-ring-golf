import SignLogInstalledUpper2752

/-! The four prepared executions suffice for A5r. See SignLogUpperPorts2752.md. -/
noncomputable section
namespace Alias29.U2752.InstalledRows
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.Images.FieldTree (Node)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open SignerLog (sub)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (S visit)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.KeyTreeSep (KeyWord footprint_of_qall qall_root_layer)
open Uniform2752.SignRows (idx Stages)
open Uniform2752.CountScreen (newCT)
open Uniform2752.CapRowBounds (Ncap CappedFirstPass)
open LogRows (Header digit upperDigits drawSplit header payload CapPriced)
open LogRows.Orders (Root CapEvents)
open DirectRows (strictHit matchOffer)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] footprint seed message


open LogRows.Orders

def MachineRows (sk : SecretKey) (m : Message) : Prop :=
  ∀ (D : Finset Query), LogCapTail.Covers D →
    ∀ (one : ∀ q : Query, q.1 = 0 → q ∈ D)
      (u : D → Ans) (pair : Node × Node),
    evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair →
    ∀ (sa : Salt) (a : BitVec 256) (p : Digest.Place),
    Digest.pick (Signer.TopTokens.mark pair) a = some p →
    (LogRows.Reached 0 p (S sk m sa a) (extend D ∅ u) →
      OwnerAt (header (p := p) (i := 0) (fun _ => one _ rfl)) one sk m sa a u) ∧
    ∀ k : Fin 3, LogRows.Reached (UpperModel.index k) p (S sk m sa a) (extend D ∅ u) →
      UpperAt (k := k) (header (p := p) (i := UpperModel.index k) (fun _ => one _ rfl))
        one sk m sa a u

theorem MachineRows.installed {sk : SecretKey} {m : Message} (machine : MachineRows sk m) :
    Installed sk m := by
  intro D cover one u pair top sa a p pick i reach
  obtain ⟨owner,upper⟩ := machine D cover one u pair top sa a p pick
  fin_cases i
  · exact (owner reach).works
  · exact (upper 0 reach).works
  · exact (upper 1 reach).works
  · exact (upper 2 reach).works

theorem rows_of_machine (machine : ∀ sk m, MachineRows sk m) :
    ∀ sk m μ, LogCapTail.HasCappedRows sub visit S sk m μ :=
  rows2752 fun sk m => (machine sk m).installed

#print axioms MachineRows.installed
#print axioms rows_of_machine
end Alias29.U2752.InstalledRows
end
