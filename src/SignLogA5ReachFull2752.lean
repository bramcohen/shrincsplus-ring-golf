import SignLogA5ReachDown2752

/-! Charged physical exit at a full nonroot node. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}

open Stores.Owner.Heap (Waiting)
open Stores.Owner.Lazy (source openAt)

open Alias29.U2752.LogCap (OwnerFrame)
open Alias29.U2752.LogCap.OwnerPass (pad)
open RowWindow (Charge)
open Reserve (heapBlocks heapSame rankDescend)
open Uniform2752.Digest (Mark)
open Uniform2752.Loop (History)
variable {entry tree : MachineState} {tag : Mark} {fs : History Place} {ix paid : ℕ}

open Alias29.U2752.LogCap (CallerExit)
open Alias29.U2752.LogCap.OwnerPass (suffix_old suffix_new)
open SignerLog.Refusal (Row)
open Stores.OwnerOffer (Tree miss_return)

theorem physicalCaller (l : Tree) : ∃ r : Row, failedStage r = .owner ∧ l.link = r.caller := by
  cases l
  · exact ⟨.owner4,rfl,rfl⟩
  · exact ⟨.owner5,rfl,rfl⟩
  · exact ⟨.owner6,rfl,rfl⟩

theorem physicalMiss {l : Tree} {hash : Hash} (m : MissSite l s)
    (frame : OwnerFrame entry tree hash tag fs ix paid p s) :
    ∃ v, Charge hash s v 0 3 ∧ CallerExit entry tree hash tag fs ix paid p v := by
  obtain ⟨v,run,pc,zero,sp,_,mem⟩ := miss_return m.pc m.ctrl m.link
  have ok : Walk.ownerCheck (LogCap.OwnerPass.suffix l) 3 s.pc := by
    rw [m.pc]; cases l <;> decide +kernel
  have steps := Walk.ownerSteps (suffix_old l) (suffix_new l) ok run le_rfl
  have pre := Issue.OwnerExit.stopped hash steps (by rw [pc]; cases l <;> decide)
  obtain ⟨r,owner,link⟩ := physicalCaller l
  have next := frame.move (w := v) (fun q _ => congrFun mem q) (sp.trans m.stack)
  exact ⟨v,⟨fun _ post => .steps steps (.next post),3,pre,le_rfl⟩,
    r,owner,pc.trans link,next,.inl zero⟩

theorem Seeking.physicalFull (a : Seeking x A c L s s j) (eq : h = height x.p)
    (lo : 1 < j) (done : limitAt s j ≤ endAt s j)
    (frame : OwnerFrame entry tree x.h tag fs ix paid x.p s) :
    ∃ v, Charge x.h s v 0 8 ∧ CallerExit entry tree x.h tag fs ix paid x.p v := by
  obtain ⟨u,go,f,miss⟩ := fullMiss eq a.both.left a.both.ctrl a.pc a.ptr lo a.hi done
  have pre := Issue.OwnerExit.stopped x.h go
    (by rw [miss.pc]; generalize x.caller = l; cases l <;> decide)
  have front : Charge x.h s u 0 5 := ⟨fun _ post => .steps go (.next post),5,pre,le_rfl⟩
  obtain ⟨v,tail,out⟩ := physicalMiss miss
    (frame.move (w := u) (fun q _ => congrFun f.mem q) miss.stack)
  exact ⟨v,front.trans tail,out⟩

#print axioms physicalCaller
#print axioms physicalMiss
#print axioms Seeking.physicalFull
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
