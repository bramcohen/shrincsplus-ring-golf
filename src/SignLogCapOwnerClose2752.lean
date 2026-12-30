import SignLogCapOwnerStart2752
import SignLogCapPaidWitness2752
import SignLogCapInstalled2752
import SignLogOwnerLayout2752
import SignLogOwnerRow2752

/-! See docs/reduction/LogCapOwnerStart2752.md, closing either return. -/
namespace Alias29.U2752.LogCap.OwnerStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached.Route (height)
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

def Walk (z tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ) : Prop :=
  ∀ fs p s t, Start z tree h mark fs i j p s t →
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
  intro hist old pay dec place s a _ _ _ ring tab
  have front := physical_tight a ring tab
  exact front.bind (b' := 1938936+0) (o' := 655300207+84945)
    (fun u start => (walk hist place s u start).bind (b' := 0) (o' := 84945)
      (fun _ ret => close ret))

#print axioms close
#print axioms owner
end Alias29.U2752.LogCap.OwnerStart
