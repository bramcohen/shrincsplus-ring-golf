import SignLogA5ReachSpend2752
import SignLogCapIssueOwnerLoop2752
import SignLogCapInstalled2752
import SignLogOwnerRow2752
import SignLogOwnerLayout2752

/-! Share the charged endpoint with the successful halt proof. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open SignerLog (image)
open SignerLog.Scan.TargetStages.RowWindow (Charge Spends)
open SignerLog.Scan.TargetStages.Issue.Opening
open Signer.Scan (Paying)
open Signer.Scan.Attached.Route (Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys (selectPhys)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
attribute [local irreducible] SaltWire.index SaltWire.hide

def Endpoint (z tree : MachineState) (h : Hash) (tag : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (Y : MachineState) : Prop :=
  CallerExit z tree h tag fs i j p Y ∨ SelectedReturn Y

def OwnerSteps (z tree : MachineState) (h : Hash) (tag : Mark) (i j : ℕ) : Prop :=
  ∀ fs s u d p R A, ScanAt z tree h tag fs i j s →
    selectPhys tag fs (h (SaltWire.index z h i)) = some p →
    Paying s u i (h (SaltWire.index z h i)) p → Steps image u 310 424 d →
    Ring extra s d p (2^25-(i+1)) (26-(j+1)) R → Tables R →
    Charge h R A 807293 32881286 → FirstSeek p R A → OwnerFrame z tree h tag fs i j p A →
    ∃ I : ℕ → ℕ → MachineState → Prop, I 1938936 655300207 A ∧ Spends h I (Endpoint z tree h tag fs i j p)

variable {z tree s Y : MachineState} {h : Hash} {tag : Mark} {fs : History Place}
    {i j : ℕ} {p : Place}

theorem Endpoint.close (scan : ScanAt z tree h tag fs i j s)
    (e : Endpoint z tree h tag fs i j p Y) :
    FixedSegment image h (Cut (Ready z tree h tag) (i+1) (j+1)) Y 0 84945 := by
  rcases e with ⟨r,owner,pc,f,tag'⟩|⟨l,r,k,pairs,back,count,ready⟩
  · exact ((f.back scan owner pc).exit installed tag').weaken le_rfl (by decide)
  · exact selected_segment log_layout tail_code (reject_post (reject installed.exit h))
      back count ready

theorem OwnerSteps.budget (localSteps : OwnerSteps z tree h tag i j) :
    OwnerWithDecode z tree h tag i j := by
  intro fs s u d p R scan sel pay decode ring tab
  obtain ⟨A,install,start⟩ := firstSeek h ring
  obtain ⟨I,init,step⟩ :=
    localSteps fs s u d p R A scan sel pay decode ring tab install start (start.frame scan ring tab)
  obtain ⟨Y,run,last⟩ := step.finish init
  exact ((install.trans run).segment (Endpoint z tree h tag fs i j p) last).bind
    (fun _ e => e.close scan)

#print axioms Endpoint.close
#print axioms OwnerSteps.budget
end Alias29.U2752.LogCap
