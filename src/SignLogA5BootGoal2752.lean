import SignLogA5Launch2752

/-! See SignLogA5Launch2752.md, HT3 boot handoff. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 22000

def launchGoal : Prop :=
  ∀ x : Paid, TopBank x.old → ∃ d w z c, Steps image x.t z c w ∧ z ≤ 5833 ∧
    c ≤ 6058 ∧ Launch x d w

def topBoundsGoal : Prop := ∀ x : Paid, TopBounds x.tree

def returnedBoundsGoal : Prop :=
  ∀ sk m h roots tree, LogCap.BootProof.Returned sk m h roots tree → TopBounds tree

def returnedRootsGoal : Prop :=
  ∀ sk m h roots tree, LogCap.BootProof.Returned sk m h roots tree →
    ∃ c, HT3.Opening.Roots tree c

theorem boundsFromReturnedRoots (pr : returnedRootsGoal) : returnedBoundsGoal := by
  intro sk m h roots tree ret
  obtain ⟨c,orig⟩ := pr sk m h roots tree ret
  exact boundsOfRoots orig

theorem boundsFromReturned (pr : returnedBoundsGoal) : topBoundsGoal :=
  fun x => pr x.sk x.m x.h x.roots x.tree x.returned

theorem launchFromBoot (pr : topBoundsGoal) : launchGoal :=
  fun x bank => launchOfBounds x bank (pr x)

#print axioms boundsFromReturnedRoots
#print axioms boundsFromReturned
#print axioms launchFromBoot
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
