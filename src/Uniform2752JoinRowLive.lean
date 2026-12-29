import Uniform2752JoinRowPath
import Uniform2752JoinStartup

/-! The physical invariant at seek, recovery and callback boundaries. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

structure Live (l : Layer) (s : MachineState) : Prop where
  state : State l s
  mode : Lazy l s
  ctrl : s.getReg .x3 = 0xb2000
  pos : s.getMem 0xb2008 = s.getMem 0x2008
  kids : read s (base 1+16) = base 2

theorem Live.initial (ready : LowerFrames.Ready l s t) : Live l t := by
  have bound := count_le l
  have len := LowerFrames.length_eq l
  have hi : 3 < count l := by cases l <;> decide
  have h := ready.read 1 le_rfl (by omega)
  refine ⟨.initial ready,⟨ready.batch,ready.root,?_,ready.mode,ready.packet,ready.size,
    ready.output,ready.radix⟩,ready.control,?_,?_⟩
  · rw [ready.last,show count l-1 = LowerFrames.length l by omega];rfl
  · rw [ready.index]
    apply ready.mem _ (by decide) (by decide)
    right
    change base (LowerFrames.length l+1) ≤ 0xb2008
    unfold base
    omega
  · rw [left_read h (by omega),if_pos (by omega)]

theorem Live.move (h : Live l s) (path : Path l q i s t n) : Live l t :=
  ⟨path.state,h.mode.later path.regs,(path.regs _ (by decide)).trans h.ctrl,
    path.transfer.2.trans (h.pos.trans path.tree.symm),path.kids.trans h.kids⟩

theorem Live.back (h : Live l s) (again : Again q l s t) (root : s.getReg .x4 = s.getReg .x6) :
    Live l t ∧ AtSeek t l 1 := by
  obtain ⟨restore,pos⟩ := again.restored h.pos
  obtain ⟨mode,pc⟩ := h.mode.retry again root
  exact ⟨⟨h.state.retry again h.pos,mode,again.next.ctrl,pos,
    (restore.frames _ (by decide) (by decide) (by constructor <;> decide)).trans h.kids⟩,pc⟩

#print axioms Live.initial
#print axioms Live.move
#print axioms Live.back
end
end Alias29.U2752.JoinSweep.Physical
