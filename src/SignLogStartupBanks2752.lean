import SignLogTraversalBanks2752
import SignLogHT3Within2752
import SignLogBankSteps2752
import SignTopTokens
import SignCounts2752

/-! Use the very same legacy endpoint on the log image. No comparison
of runs with differing control addresses or lengths is required. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem installedBanks {entry s : MachineState} {sk : SecretKey} {msg : Message}
    (inv : Signer.Entry.Invocation sk msg entry s) (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ w i j, (∀ fuel, evalWithAnswerFn h (Riscv.execute SignerLog.image (fuel+i) s) =
        (evalWithAnswerFn h (Riscv.execute SignerLog.image fuel w)).charge j 380724) ∧
      i ≤ 31226465 ∧ j ≤ 89047877 ∧
      HT3.Launch.Loaded .sign h (sk.extractLsb' 128 128) 0x1010 0x18d0 w ∧ StartupBanks w := by
  have boot : BootZero s := fun q lo hi => inv.zero q (Or.inr (by omega)) (by omega)
  obtain ⟨w,i,j,inside,run,hi,hj,loaded,banks⟩ := bounded_signer_banks inv.pc inv.index key h
  rw [inv.ret,inv.base] at loaded
  exact ⟨w,i,j,runs inside run,hi,hj,loaded,banks boot⟩

#print axioms installedBanks
end Alias29.U2752.SignerLog.HT3Clear

namespace Alias29.U2752.LogCap.Banks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.SignerLog.HT3Walk (WalkWrites)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {entry tree w s t u v a b : MachineState} {h : Hash} {mark : Mark}
  {p : Node × Node} {src : Nat → Word} {seed128 : BitVec 128}

theorem beforeResume (copy : Signer.SaveTop.Done (tree.setPC 0x1018) s src)
    (tokens : Signer.TopTokens.Exit s t p) (tables : Signer.Counts.Done t u)
    (narrow : Signer.Narrow.Done u v) (ready : Signer.Scan.Seed.Ready entry h v a) :
    BankFrame tree a := by
  intro q low _
  exact (ready.high q (by omega)).trans ((narrow.frame q (by omega)).trans
    ((tables.frame q (by omega)).trans ((tokens.frame q (by omega)).trans
      ((copy.frame q (by omega)).trans MachineState.getMem_setPC))))

/-- The initial HT0 buffer is available to ownerStart beside the first scan.
After a paid visit the persistent scan invariant only needs the top bank. -/
theorem firstFromSeek (installed : Windows SignerLog.image)
    (loaded : HT3.Launch.Loaded .sign h seed128 0x1010 0x18d0 w) (boot : StartupBanks w)
    (walk : WalkWrites w tree) (copy : Signer.SaveTop.Done (tree.setPC 0x1018) s src)
    (tokens : Signer.TopTokens.Exit s t p) (tables : Signer.Counts.Done t u)
    (narrow : Signer.Narrow.Done u v) (ready : Signer.Scan.Seed.Ready entry h v a)
    (d : Signer.Scan.FirstResume entry h mark a) (zero : a.getMem SignerLog.Log.LOG = 0)
    (counts : Signer.Scan.allCounts (Signer.Scan.Bitmap.mem a))
    (path : Signer.Scan.SavedPath.Data tree a)
    (high : ∀ x : Word, 0xff6000 ≤ x.toNat → a.getMem x = entry.getMem x)
    (seed : ∀ x : Word, x = 16 ∨ x = 24 → a.getMem x = entry.getMem x)
    (stored : StoredRoot tree a mark) (pads : PadZero a) :
    ∃ z, SignerLog.Scan.ExitLink SignerLog.image h a z 33 ∧
      ScanB entry tree h mark [] 0 0 z ∧ LowerBank .ht0 z := by
  have frame := (walk.fromSeek loaded).trans (beforeResume copy tokens tables narrow ready)
  have start := boot.move frame
  obtain ⟨z,link,scan,last⟩ := first_exact installed start.1 d zero counts path high seed stored pads
  exact ⟨z,link,scan,last.lower start.2⟩

#print axioms beforeResume
#print axioms firstFromSeek
end Alias29.U2752.LogCap.Banks
