import SignLogIndexedChoice2752
import SignLogMarkTail2752

/-! Fix the mark from the actual successful root and retain the startup
state used by the visit comparison. See SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open SignerLog (sub)
open SignerLog.Scan (Both)
open SignerLog.Scan.TargetStages (startup common Started visit)
open Uniform2752.Asked (calls)
open Uniform2752.Digest (Mark)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.GiveUp.Phys.LogCapPrefix (capDriver gaveUpCap gaveUpCap_iff_stopped)
open SignLogCapPotential (stopped)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {mark : Mark}

theorem indexed_start
    (order : bootStop (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ 4416150000)
    (safe : ∀ q ∈ calls h (bothRun sk m), common q)
    (state : (bootRun sk m h).1.getReg .x2 = 0x18d0)
    (ix : (bootRun sk m h).1.getMem 0x18d0 = 0) (paid : (bootRun sk m h).1.getMem 0x18d8 = 0)
    (both : Both [] (bootRun sk m h).1)
    (d : Carry (tailEntry sk m) tree h mark (bootRun sk m h).1) :
    IndexedFront sk m tree h mark ∧ Started sk m h (evalWithAnswerFn h (startup sk m)) := by
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨ready,steps,trace⟩ := boot_front order limit state ix paid both d
  obtain ⟨_,same⟩ := boot_before_scan order (by omega)
  refine ⟨IndexedFront.of_ready ready (by rw [steps,same]; exact room),?_,rfl⟩
  rw [trace]
  exact safe

def RootPaths (sk : SecretKey) (m : Message) : Prop :=
  ∀ (h : Hash) (p : Node × Node), evalWithAnswerFn h (root scanFull sk) = some p →
    ∃ tree v, IndexedFront sk m tree h (Signer.TopTokens.mark p) ∧ Started sk m h v ∧
      SelectedPaths (tailEntry sk m) tree v h (Signer.TopTokens.mark p)

theorem RootPaths.stops (paths : RootPaths sk m) (h : Hash) (p : Node × Node)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p)
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    stopped (capDriver (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m (tailEntry sk m))
      0 0 [] h = 1 := by
  obtain ⟨tree,v,front,start,lower⟩ := paths h p pair
  exact front.stops (lower.paid start) miss

theorem RootPaths.cover (paths : RootPaths sk m) (h : Hash) (p : Node × Node)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p)
    (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    gaveUpCap (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m (tailEntry sk m) h = true :=
  (gaveUpCap_iff_stopped _ _ _ _).mpr (paths.stops h p pair miss)

#print axioms indexed_start
#print axioms RootPaths.stops
#print axioms RootPaths.cover
end
end Alias29.U2752.LogCap
