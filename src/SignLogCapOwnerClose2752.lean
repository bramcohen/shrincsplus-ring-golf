import SignLogCapOwnerStart2752
import SignLogCapPaidWitness2752
import SignLogCapInstalled2752
import SignLogOwnerLayout2752
import SignLogOwnerRow2752

/-! See docs/reduction/LogCapOwnerStart2752.md, closing either return. -/
namespace Alias29.U2752.LogCap.OwnerStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.Contest Alias29.SignRetry
open Signer.Scan (Paying)
open Signer.Scan.Attached.Route (height Ring)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue.Opening
  (SelectedReturn selected_segment log_layout tail_code reject_post)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Returned (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (t : MachineState) : Prop :=
  SelectedReturn t ∨
    (Retry z tree h mark fs i j p t ∧ t.pc = (height p).link ∧
      t.getReg .x2 = 0x18d0 ∧ (t.getReg .x10 = 0 ∨ t.getReg .x10 = 4))

/-- Keep the same paid decode and ring cursor for the selected path. -/
def Source (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (s : MachineState) : Prop :=
  ∃ old t d, ScanAt z tree h mark fs i j old ∧
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p ∧
    Paying old t i (h (SaltWire.index z h i)) p ∧ Steps image t 310 424 d ∧
    Ring extra old d p (2^25-(i+1)) (26-(j+1)) s ∧ Tables s

def Walk (z tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ) : Prop :=
  ∀ fs p s t, Source z tree h mark fs i j p s → Start z tree h mark fs i j p s t →
    FixedSegment image h (Returned z tree h mark fs i j p) t 1938936 655300207

variable {z tree t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

theorem close (ret : Returned z tree h mark fs i j p t) :
    FixedSegment image h (Cut (Ready z tree h mark) (i+1) (j+1)) t 0 84945 := by
  rcases ret with ⟨l,r,k,pairs,back,count,ready⟩|⟨retry,pc,stack,status⟩
  · exact selected_segment log_layout tail_code
      (reject_post (reject installed.exit h)) back count ready
  · exact ((retry.back pc stack).exit installed status).weaken le_rfl (by decide)

theorem owner (walk : Walk z tree h mark i j) : OwnerWithDecode z tree h mark i j := by
  intro hist old pay dec place s a sel paid run ring tab
  have source : Source z tree h mark hist i j place s :=
    ⟨old,pay,dec,a,sel,paid,run,ring,tab⟩
  have front := physical_tight a ring tab
  rw [show (2746229 : ℕ) = 807293 + (1938936 + 0) from rfl,
      show (688266438 : ℕ) = 32881286 + (655300207 + 84945) from rfl]
  refine front.bind (b' := 1938936 + 0) (o' := 655300207 + 84945) ?_
  intro u start
  refine (walk hist place s u source start).bind (b' := 0) (o' := 84945) ?_
  intro v ret
  exact close ret

#print axioms close
#print axioms owner
end Alias29.U2752.LogCap.OwnerStart
