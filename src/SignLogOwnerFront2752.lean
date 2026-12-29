import SignLogCapBootSpan2752
import SignLogOwnerBuffers2752
import SignLogHigh2752
import SignLogIndexedBootRecord2752
import SignLogHT3Path2752

/-! See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan.PathWire (profile ownerRow)
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

structure OwnerStartup (sk : SecretKey) (m : Message) (h : Hash) : Prop where
  span : LogCap.BootSpan (LogCap.tailEntry sk m) (evalWithAnswerFn h (startup sk m))
  high : ∀ x : Word, 0xff6000 ≤ x.toNat →
    (evalWithAnswerFn h (startup sk m)).getMem x = (LogCap.tailEntry sk m).getMem x
  seed : SeedWords (LogCap.tailEntry sk m) (evalWithAnswerFn h (startup sk m))

theorem owner_startup {sk : SecretKey} {m : Message} {h : Hash}
    {tree : MachineState} {p : Node × Node}
    (frame : LogCap.BootFrame (LogCap.tailEntry sk m) tree h p
      (evalWithAnswerFn h (LogCap.bothRun sk m)).1)
    (room : (evalWithAnswerFn h (LogCap.bothRun sk m)).2.steps + 33 ≤ 4416150000)
    (span : LogCap.BootSpan (LogCap.tailEntry sk m) (evalWithAnswerFn h (LogCap.bothRun sk m)).1) :
    OwnerStartup sk m h := by
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have start := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  refine ⟨?_,?_,?_⟩
  · rw [start]
    exact span.first
  · intro x lo
    rw [start,LogCap.first_mem _ _ (by omega)]
    exact frame.high x lo
  · intro x hx
    rw [start,LogCap.first_mem _ _ (by rcases hx with rfl|rfl <;> decide)]
    exact frame.seed x hx

theorem OwnerStartup.buffers {sk : SecretKey} {m : Message} {h : Hash}
    {mark : Mark} {a : BitVec 256} {p : Place} (top : OwnerStartup sk m h)
    (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p) :
    Buffers (profile p) (ownerRow a (profile p))
      (ownerStart (evalWithAnswerFn h (startup sk m)) sa a p target) := by
  have span := top.span
  have same : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [same] at span
  exact startup_buffers (sk,m) (fun x lo hi => span x (by omega) hi) sa target pick

#print axioms owner_startup
#print axioms OwnerStartup.buffers
end Alias29.U2752.SignerLog.Scan.TargetStages
