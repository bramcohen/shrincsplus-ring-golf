import SignLogScanBanks2752

/-! See SignLogRetainedBankFrom2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Images
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure BankFrom (tree s : MachineState) : Prop where
  small : TopBank s
  kept : Alias29.U2752.Retained.Kept tree s

def ScanKept (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (s : MachineState) : Prop :=
  LogCap.ScanAt entry tree h mark fs i j s ∧ BankFrom tree s

variable {s t u entry tree : MachineState} {l : Layer} {p : Place} {a : BitVec 256}
  {i j : ℕ} {h : Hash} {mark : Mark} {fs : History Place}

theorem BankFrame.kept (f : BankFrame s t) : Alias29.U2752.Retained.Kept s t := by
  apply Alias29.U2752.Retained.Kept.of_frame
  intro q hq
  unfold Alias29.U2752.Retained.Bank at hq
  exact f q (by omega) (by omega)

theorem BankFrom.move (b : BankFrom tree s) (f : Alias29.U2752.Retained.Kept s t) :
    BankFrom tree t :=
  ⟨b.small.move f,b.kept.trans f⟩

theorem BankFrom.extend (b : BankFrom tree s) (f : BankFrame s t) :
    BankFrom tree t :=
  b.move f.kept

theorem ScanKept.reenter (b : BankFrom tree s)
    (d : LogCap.ScanAt entry tree h mark fs i j (LogCap.reenter s)) :
    ScanKept entry tree h mark fs i j (LogCap.reenter s) := by
  have f : BankFrame s (LogCap.reenter s) :=
    fun q lo _ => LogCap.reenter_mem s q (.inr (by omega))
  exact ⟨d,b.extend f⟩

#print axioms BankFrame.kept
#print axioms BankFrom.move
#print axioms BankFrom.extend
theorem ScanKept.scan (b : ScanKept entry tree h mark fs i j s) :
    ScanB entry tree h mark fs i j s := ⟨b.1,b.2.small⟩

#print axioms ScanKept.scan
#print axioms ScanKept.reenter
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
