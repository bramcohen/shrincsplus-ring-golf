import SignLogIndexedRoot2752

/-! The capped boot frame, with the root tokens and count table retained.
See SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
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
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

structure BootFrame (entry tree : MachineState) (h : Hash) (p : Node × Node)
    (s : MachineState) : Prop where
  pc : bootStop s
  state : s.getReg .x2 = 0x18d0
  counter : s.getMem 0x18d0 = 0
  paid : s.getMem 0x18d8 = 0
  log : s.getMem SignerLog.Log.LOG = 0
  bitmap : Bitmap.inv [] (Bitmap.mem s)
  saved : Saved entry h s
  table : Alias29.Images.Hot.Table s
  tokens : Stored s p
  path : SavedPath.Data tree s
  high : ∀ x : Word, 0xff6000 ≤ x.toNat → s.getMem x = entry.getMem x
  seed : ∀ x : Word, x = 16 ∨ x = 24 → s.getMem x = entry.getMem x
  counts : allCounts (Bitmap.mem s)

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {p : Node × Node}

theorem BootFrame.front
    (d : BootFrame (tailEntry sk m) tree h p (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ 4416150000)
    (safe : ∀ q ∈ calls h (bothRun sk m), common q) :
    IndexedFront sk m tree h (mark p) ∧ Started sk m h (evalWithAnswerFn h (startup sk m)) := by
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,_⟩ := boot_before_scan d.pc (by omega)
  have frame : BootFrame (tailEntry sk m) tree h p (bootRun sk m h).1 := by rw [same]; exact d
  exact indexed_start d.pc room safe frame.state frame.counter frame.paid
    ⟨frame.bitmap,logInv_nil frame.log⟩
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts⟩

def BootPaths (sk : SecretKey) (m : Message) : Prop :=
  ∀ (h : Hash) (p : Node × Node), evalWithAnswerFn h (root scanFull sk) = some p →
    ∃ tree, BootFrame (tailEntry sk m) tree h p (evalWithAnswerFn h (bothRun sk m)).1 ∧
      (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ 4416150000 ∧
      (∀ q ∈ calls h (bothRun sk m), common q) ∧
      (Started sk m h (evalWithAnswerFn h (startup sk m)) →
        PaidProgress (tailEntry sk m) tree h (mark p) (visit sk m))

theorem BootPaths.stops (paths : BootPaths sk m) (h : Hash) (p : Node × Node)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p)
    (miss : (evalWithAnswerFn h (SignerLog.sub.run .sign (sk,m))).output = none) :
    stopped (capDriver (jobPhys (mark p) (visit sk m)) m (tailEntry sk m)) 0 0 [] h = 1 := by
  obtain ⟨tree,frame,room,safe,paid⟩ := paths h p pair
  obtain ⟨front,start⟩ := frame.front room safe
  exact front.stops (paid start) miss

#print axioms BootFrame.front
#print axioms BootPaths.stops
end
end Alias29.U2752.LogCap
