import SignLogIndexedChoice2752
import SignLogKeyTail2752
import SignLogIndexedBootRecord2752
import SignLogCapBootSpan2752
import Top2752Narrow
namespace Alias29.U2752.LogCap
noncomputable section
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
end
noncomputable section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.Signer.Scan
open Signer.TopTokens (Stored mark)
open SignerLog.Scan (Both logInv_nil)
open SignerLog.Scan.TargetStages (startup common Started visit)
open Uniform2752.Asked (calls)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.GiveUp.Phys.LogCapPrefix (capDriver)
open SignLogCapPotential (stopped)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {p : Node × Node}

theorem BootFrame.front
    (d : BootFrame (tailEntry sk m) tree h p (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ 4416150000)
    (safe : ∀ q ∈ calls h (bothRun sk m), common q)
    (span : BootSpan (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    IndexedFront sk m tree h (mark p) ∧ Started sk m h (evalWithAnswerFn h (startup sk m)) := by
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,_⟩ := boot_before_scan d.pc (by omega)
  have frame : BootFrame (tailEntry sk m) tree h p (bootRun sk m h).1 := by rw [same]; exact d
  obtain ⟨l,r⟩ := Top.root_small h sk pair
  have pads : PadZero (bootRun sk m h).1 := by rw [same]; exact span.pads
  exact indexed_start d.pc room safe frame.state frame.counter frame.paid
    ⟨frame.bitmap,logInv_nil frame.log⟩
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,⟨rfl,frame.identity⟩,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩

def BootPaths (sk : SecretKey) (m : Message) : Prop :=
  ∀ (h : Hash) (p : Node × Node), evalWithAnswerFn h (root scanFull sk) = some p →
    ∃ tree, BootFrame (tailEntry sk m) tree h p (evalWithAnswerFn h (bothRun sk m)).1 ∧
      (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ 4416150000 ∧
      (∀ q ∈ calls h (bothRun sk m), common q) ∧
      BootSpan (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1 ∧
      (Started sk m h (evalWithAnswerFn h (startup sk m)) →
        PaidProgress (tailEntry sk m) tree h (mark p) (visit sk m))

theorem BootPaths.stops (paths : BootPaths sk m) (h : Hash) (p : Node × Node)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p)
    (miss : (evalWithAnswerFn h (SignerLog.sub.run .sign (sk,m))).output = none) :
    stopped (capDriver (jobPhys (mark p) (visit sk m)) m (tailEntry sk m)) 0 0 [] h = 1 := by
  obtain ⟨tree,frame,room,safe,span,paid⟩ := paths h p pair
  obtain ⟨front,start⟩ := frame.front room safe span pair
  exact front.stops (paid start) miss
end
end Alias29.U2752.LogCap
