import SignCallFloor2752
import SignLogIndexedBootPaths2752
import SignLogBootRootTransfer2752

/-! Two projections of the physical boot. See SignLogPhysicalBoot2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.HT3.Opening (Roots)
open SignerLog.Scan (logInv_nil)
open Signer.TopTokens (mark)
open SignerLog.Scan.TargetStages (startup)
open SignerLog.Scan.TargetStages.Retry.A5
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def PhysicalResult (sk : SecretKey) (m : Message) (h : Hash) : Prop :=
  let u := (evalWithAnswerFn h (bothRun sk m)).1
  ((∃ t, SignerLog.CapIssue.Arrived (tailEntry sk m) h t ∧
    t.pc = 0x1010 ∧ t.getReg .x10 = 0) ∧ ¬ bootStop u) ∨
  ∃ t c, BootFrame (tailEntry sk m) t h (chosenPair t) u ∧
    BootSpan (tailEntry sk m) u ∧
    (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ CYCLE_LIMIT ∧ Roots t c

theorem bootOfResult (out : ∀ sk m h, PhysicalResult sk m h) : SignFloor.BootGoal := by
  intro sk m h
  rcases out sk m h with ⟨miss,_⟩ | ⟨tree,c,d,span,limit,roots⟩
  · exact .inl miss
  obtain ⟨same,_⟩ := boot_before_scan d.pc (by omega)
  let p := chosenPair tree
  have frame : BootFrame (tailEntry sk m) tree h p (bootRun sk m h).1 := by
    rw [same]
    exact d
  have pads : PadZero (bootRun sk m h).1 := by rw [same]; exact span.pads
  obtain ⟨l,r⟩ := roots.smallPair
  have inv : Carry (tailEntry sk m) tree h (mark p) (bootRun sk m h).1 :=
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,⟨rfl,frame.identity⟩,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩
  have first := (boot_front d.pc limit frame.state frame.counter frame.paid
    ⟨frame.bitmap,logInv_nil frame.log⟩ inv).1
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at first
  exact .inr ⟨tree,mark p,trivial,first⟩

theorem rootsOfResult (out : ∀ sk m h, PhysicalResult sk m h) : returnedRootsGoal := by
  intro sk m h p tree ret
  obtain ⟨d,_,_,_⟩ := ret.boot
  rcases out sk m h with ⟨_,miss⟩ | ⟨t,c,frame,_,_,roots⟩
  · exact (miss d.pc).elim
  exact ⟨c,roots.sameSave frame.path d.path ret.chosen.bounds⟩

theorem launchOfResult (out : ∀ sk m h, PhysicalResult sk m h) : launchGoal :=
  launchFromBoot (boundsFromReturned (boundsFromReturnedRoots (rootsOfResult out)))

#print axioms bootOfResult
#print axioms rootsOfResult
#print axioms launchOfResult
end Alias29.U2752.LogCap.BootProof
