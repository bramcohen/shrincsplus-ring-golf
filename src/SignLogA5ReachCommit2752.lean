import SignLogA5ReachMenu2752

/-! Return from the installed tip without extra cycles. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip
open Signer (OwnerMenu OwnerTip)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

open Alias29.U2752.Signer.Scan.Stores
open OwnerMenu
open Uniform2752.Digest (Place)
variable {q : Hash}

theorem payResume {d : Place} (e : Entry s p f a n) (back : Back q s u v p f a n)
    (pass : s.getReg .x7 = 0) :
    ∃ t, Meter q d v t (cost v a n) 0 0 ∧ OwnerTip.Done v t p f a n ∧
      OwnerMenu.Result q s u t p f a n ∧ t.pc = resumePC p := by
  obtain ⟨t,run,done⟩ := finishAt (placed e.site) back.toReturned
  have out := installed e back done
  have pc : t.pc = resumePC p := by rw [out.pc,dispatch,if_pos pass]
  have stop : ¬ Direct.inside Issue.OwnerExit.windows t.pc := by
    rw [pc]
    rcases e.site with rfl|rfl|rfl <;> decide
  exact ⟨t,by simpa only [Nat.sub_self] using Meter.steps q d run stop,done,out,pc⟩

#print axioms payResume
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
