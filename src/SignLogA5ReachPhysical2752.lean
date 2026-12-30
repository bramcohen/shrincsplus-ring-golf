import SignLogA5ReachCharged2752
import SignLogA5ReachLift2752
import SignLogA5OwnerTables2752

/-! Reduction to seek transitions and reached selected acceptance. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open SignerLog (image)
open SignerLog.Scan.TargetStages.RowWindow (Charge Spends)
open SignerLog.Scan.TargetStages.Issue.Opening
open Signer.Scan (Paying)
open Signer.Scan.Attached.Route (Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys (selectPhys)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
attribute [local irreducible] SaltWire.index SaltWire.hide

open OwnerPass (Checkpoints LocalSeek Lifted slots pad cycleCredit cycleBound)

def PhysicalSeek (z tree : MachineState) (h : Hash) (tag : Mark) (i j : ℕ) : Prop :=
  ∀ fs s u d p R A, ScanAt z tree h tag fs i j s →
    selectPhys tag fs (h (SaltWire.index z h i)) = some p →
    Paying s u i (h (SaltWire.index z h i)) p → Steps image u 310 424 d →
    Ring extra s d p (2^25-(i+1)) (26-(j+1)) R → Tables R →
    Charge h R A 807293 32881286 → FirstSeek p R A → OwnerFrame z tree h tag fs i j p A →
    ∃ S : Checkpoints, S 788936 461930429 A ∧
      LocalSeek h (OwnerFrame z tree h tag fs i j p) (CallerExit z tree h tag fs i j p) S

theorem PhysicalSeek.steps {z tree : MachineState} {h : Hash} {tag : Mark} {i j : ℕ}
    (seek : PhysicalSeek z tree h tag i j) : OwnerSteps z tree h tag i j := by
  intro fs s u d p R A scan sel pay decode ring tab install start frame
  obtain ⟨S,init,step⟩ := seek fs s u d p R A scan sel pay decode ring tab install start frame
  obtain ⟨num,small,_⟩ := start.fresh.amount
  have cap := cycleBound (le_of_eq num)
  exact ⟨Lifted (OwnerFrame z tree h tag fs i j p) S,
    ⟨788936,461930429,init,frame,by omega,by omega,by omega⟩,step.lift⟩

open Alias29.Images.FieldTree (Node)
open Signer.TopTokens (mark)
open SignerLog.CapIssue (SelectedCheck Continuations chargedContinuations packetKey)

theorem physicalContinuations {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}
    {tree : MachineState}
    (seek : ∀ i j, PhysicalSeek (tailEntry sk m) tree h (mark p) i j)
    (check : SelectedCheck (tailEntry sk m) tree h (mark p) m (packetKey h p)) :
    Continuations sk m h p tree :=
  chargedContinuations (fun i j => (seek i j).steps) check

#print axioms PhysicalSeek.steps
#print axioms physicalContinuations
end Alias29.U2752.LogCap
