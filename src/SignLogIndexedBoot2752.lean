import SignLogIndexedBootRecord2752
import SignLogCapBootSpan2752
import Top2752Narrow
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
  have pads : PadZero (bootRun sk m h).1 := by
    rw [same]
    intro x hx
    have := hx.bounds
    refine (span x (by omega) (by omega)).trans ?_
    have base : dataBase (SignerLog.sub.image .sign) = 0xff6000 := SignerLog.base_eq
    have len : (SignerLog.sub.image .sign).data.length = 40960 := Signer.data_length
    exact ShrincsGolfCandidate.S2795.Machine.Base.initialState_sign_getMem_zero
      SignerLog.sub (sk,m) x rfl rfl (by omega) (by rw [base]; omega) (by rw [base,len]; decide)
  exact indexed_start d.pc room safe frame.state frame.counter frame.paid
    ⟨frame.bitmap,logInv_nil frame.log⟩
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,rfl,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩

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

#print axioms BootFrame.front
#print axioms BootPaths.stops
end
end Alias29.U2752.LogCap
