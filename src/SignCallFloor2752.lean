import SignLogFloorScan2752
import SignLogFloorStart2752
import Uniform2752FloorBridge
import InitialStateStackPointer
import HonestSuccessExec

/-! F on the capped signer, conditional only on the named S11 boot
dichotomy. See docs/reduction/SignLogCapFloor2752.md. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest
open LogCap (tailEntry Ready)
open SignerLog.CapIssue (Boot Arrived)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

namespace SignFloor

def BootGoal : Prop :=
  ∀ (sk : SecretKey) (m : Message) (h : Hash),
    Boot (tailEntry sk m) h (fun _ _ => True)

def ToScan (z : MachineState) (h : Hash) : Prop :=
  ∃ tree mark s, Arrived z h s ∧ Ready z tree h mark 0 0 s

theorem toScan {z : MachineState} {h : Hash} {fuel : Nat}
    (boot : Boot z h (fun _ _ => True))
    (ok : (evalWithAnswerFn h (Riscv.execute SignerLog.image fuel z)).exit = .success) :
    ToScan z h := by
  rcases boot with ⟨t,past,pc,bad⟩ | ⟨tree,mark,_,start⟩
  · have path : Span h z t 0 := Span.ofPath past
    obtain ⟨_,win,_⟩ := path.peel ok
    exact (no_success win (SignerLog.CapIssue.miss pc bad)).elim
  · exact ⟨tree,mark,_,SignerLog.CapIssue.stopped SignerLog.image h
      (fun u => u.pc = 0x1238) CYCLE_LIMIT z,start⟩

theorem exec_floor {sk : SecretKey} {m : Message} {h : Hash} {fuel : Nat}
    (start : ToScan (tailEntry sk m) h)
    (ok : (evalWithAnswerFn h
      (Riscv.execute SignerLog.image fuel (tailEntry sk m))).exit = .success) :
    3219371 ≤ calls h (Riscv.execute SignerLog.image fuel (tailEntry sk m)) := by
  obtain ⟨tree,mark,s,arr,fs,scan⟩ := start
  have span : Span h (tailEntry sk m) s 0 := Span.ofPath arr
  have pc : (tailEntry sk m).pc = 0x1000 := initialState_pc _ _ _
  obtain ⟨r,win,le⟩ := (scan_credit pc span scan.pc).peel ok
  exact le_trans (Nat.add_le_add_left (scan_floor scan win) 380723) le

#print axioms toScan
#print axioms exec_floor
end SignFloor

theorem successful_sign_calls_of_boot (boot : SignFloor.BootGoal)
    (sk : SecretKey) (m : Message) (h : Hash)
    (ok : (evalWithAnswerFn h
      (machinePrograms images2752 .sign (sk, m))).isSome = true) :
    3217187 ≤ calls h (machinePrograms images2752 .sign (sk, m)) := by
  have success : (evalWithAnswerFn h (Riscv.execute SignerLog.image CYCLE_LIMIT
      (tailEntry sk m))).exit = .success := by
    apply (images2752.run_output_isSome_iff h .sign (sk,m)).mp
    simpa only [machinePrograms,evalWithAnswerFn_map] using ok
  have start := SignFloor.toScan (boot sk m h) success
  have paid := SignFloor.exec_floor start success
  unfold machinePrograms
  rw [calls_map,Uniform2752.FloorBridge.run_calls]
  exact le_trans (by decide : 3217187 ≤ 3219371) paid

#print axioms successful_sign_calls_of_boot
end Alias29.U2752
