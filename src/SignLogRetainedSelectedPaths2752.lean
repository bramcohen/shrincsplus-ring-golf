import SignLogA5History2752
import SignLogIndexedChoice2752

/-! A selected visit's paid-path witness, with the retained bank at every failure. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan (Paying)
open Alias29.U2752.Signer.Scan.Attached.Route (Request)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark)
open LogCap (ComparedVisit answer)
set_option autoImplicit false
set_option maxRecDepth 22000

def SelectedKept (entry tree v : MachineState) (h : Hash) (mark : Mark) : Prop :=
  ∀ fs i j old, ScanKept entry tree h mark fs i j old → ∀ p t,
    selectPhys mark fs (answer entry h i) = some p → Paying old t i (answer entry h i) p →
    let T := (program v).S (LogCap.saltAt entry h i) (answer entry h i)
    Reached h T p ∧ ∃ decoded w a b, ExitLink image h t w a ∧
      Request LogCap.extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧
      ComparedVisit h w T p b ∧ a+b+5 ≤ 2839000000 ∧
      ∀ f, T.outcome h p = .inl f → BankFrom tree (runPrefix h w f).1

structure PaidKept (x : Paid) : Prop where
  bankFrom : BankFrom x.tree x.old

theorem PaidKept.ofScan {x : Paid}
    (scan : ScanKept x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i x.j x.old) :
    PaidKept x := ⟨scan.2⟩

#print axioms PaidKept.ofScan
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
