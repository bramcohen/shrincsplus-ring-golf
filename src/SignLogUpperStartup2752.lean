import SignLogUpperLaunch2752
import SignLogIndexedBootProof2752

/-! See SignLogUpperStartup2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open LogCap (boot_front boot_before_scan bootRun)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def LaunchSupply (sk : SecretKey) (m : Message) : Prop :=
  ∀ (g : Hash) (p : Node × Node), evalWithAnswerFn g (Top.root Top.scanFull sk) = some p →
    ∃ tree, LogCap.Ready (initialState sub .sign (sk,m)) tree g (Signer.TopTokens.mark p) 0 0
      (evalWithAnswerFn g (launch sk m))

variable {sk : SecretKey} {m : Message}

theorem LaunchSupply.of_paths (paths : LogCap.BootPaths sk m) : LaunchSupply sk m :=
  fun _ _ pair => launch_ready paths (Carry.pair_good pair)

theorem LaunchSupply.of_returned
    (found : ∀ (g : Hash) (p : Node × Node), evalWithAnswerFn g (Top.root Top.scanFull sk) = some p →
      ∃ tree, LogCap.BootProof.Returned sk m g p tree) : LaunchSupply sk m := by
  intro g p pair
  obtain ⟨tree,ret⟩ := found g p pair
  obtain ⟨d,room,safe,span⟩ := ret.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,_⟩ := LogCap.boot_before_scan d.pc (by omega)
  have frame : LogCap.BootFrame (LogCap.tailEntry sk m) tree g p (LogCap.bootRun sk m g).1 := by
    rw [same]
    exact d
  have start := (d.front room safe span pair).2
  obtain ⟨l,r⟩ := Top.root_small g sk pair
  have pads : LogCap.PadZero (LogCap.bootRun sk m g).1 := by rw [same]; exact span.pads
  refine ⟨tree,?_⟩
  rw [start.launch_eq.1]
  exact (LogCap.boot_front (tree := tree) (mark := Signer.TopTokens.mark p) d.pc limit
    frame.state frame.counter frame.paid ⟨frame.bitmap,logInv_nil frame.log⟩
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,⟨rfl,frame.identity⟩,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩).1

#print axioms LaunchSupply.of_paths
#print axioms LaunchSupply.of_returned
end Alias29.U2752.SignerLog.Scan.TargetStages
