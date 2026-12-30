import SignLogInstalledMachine2752
import SignLogUpperExecution2752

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

def OwnerRows (sk : SecretKey) (m : Message) : Prop :=
  ∀ (D : Finset Query), LogCapTail.Covers D →
    ∀ (one : ∀ q : Query, q.1 = 0 → q ∈ D)
      (u : D → Ans) (pair : Node × Node),
    evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair →
    ∀ (sa : Salt) (a : BitVec 256) (p : Digest.Place),
    Digest.pick (Signer.TopTokens.mark pair) a = some p →
    (LogRows.Reached 0 p (S sk m sa a) (extend D ∅ u) →
      OwnerAt (header (p := p) (i := 0) (fun _ => one _ rfl)) one sk m sa a u)

theorem machine_of_owner {sk : SecretKey} {m : Message}
    (paths : TargetStages.LaunchSupply sk m) (owner : OwnerRows sk m) :
    MachineRows sk m := by
  intro D cover one u pair top sa a p pick
  refine ⟨owner D cover one u pair top sa a p pick,?_⟩
  intro k reach
  exact TargetStages.Carry.upper_execution paths top one k
    (header (p := p) (i := UpperModel.index k) (fun _ => one _ rfl)) reach

theorem rows_of_owner (paths : ∀ sk m, LogCap.BootPaths sk m) (owner : ∀ sk m, OwnerRows sk m) :
    ∀ sk m μ, LogCapTail.HasCappedRows sub visit S sk m μ :=
  rows_of_machine fun sk m => machine_of_owner (.of_paths (paths sk m)) (owner sk m)

theorem rows_of_returned
    (found : ∀ sk m (g : Hash) (p : Node × Node),
      evalWithAnswerFn g (Top.root Top.scanFull sk) = some p →
        ∃ tree, LogCap.BootProof.Returned sk m g p tree)
    (owner : ∀ sk m, OwnerRows sk m) :
    ∀ sk m μ, LogCapTail.HasCappedRows sub visit S sk m μ :=
  rows_of_machine fun sk m => machine_of_owner (.of_returned (found sk m)) (owner sk m)

#print axioms rows_of_returned
#print axioms machine_of_owner
#print axioms rows_of_owner
end Alias29.U2752.InstalledRows
end
