import Uniform2752JoinRowServe
import Uniform2752JoinRowLive
import Uniform2752JoinReservePiece
import Uniform2752JoinLazySearch

/-! The lazy pass terminates at the offer callback or at recovery.
No uniqueness or logical tree hypothesis is needed. -/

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

theorem root_scan (live : Live l s) (pc : AtSeek s l 1) (q : Hash) :
    ∃ t n, Path l q 1 s t n ∧ (AtFull t l ∨ Found l 1 t) := by
  have bound : stepAt s 1 < 2^32 := (s.getWord32 (w (base 1+24))).isLt
  generalize eq : 2^32-stepAt s 1 = fuel
  induction fuel generalizing s with
  | zero => omega
  | succ k ih =>
    have hi : 2*1+1 < count l := by cases l <;> decide
    have f : Family l 1 s := ⟨le_rfl,hi,pc.2,live.kids⟩
    have children : Children l q 1 := fun _ low high => serve low high
    have root : TopSeek.root s = true := by rw [TopSeek.root,pc.2,live.mode.root];rfl
    obtain ⟨t,n,path,full|⟨back,_,step⟩|⟨hit,_⟩⟩ :=
      f.advance live.state live.mode children pc.1 (.inl root)
    · exact ⟨t,n,path,.inl full⟩
    · have lim : stepAt t 1 < 2^32 := (t.getWord32 (w (base 1+24))).isLt
      obtain ⟨u,m,run,out⟩ := ih (live.move path) back lim (by omega)
      exact ⟨u,_,path.trans run,out⟩
    · exact ⟨t,n,path,.inr hit⟩

#print axioms root_scan
end
end Alias29.U2752.JoinSweep.Physical

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open JoinSweep.Physical (Live Path root_scan)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

theorem physical_seek (q : Hash) (p : Place) (l : Layer) :
    PhysicalSeek q p l (JoinSweep.Physical.Live l) (JoinSweep.Physical.Live l) := by
  intro s h pc _
  obtain ⟨t,n,path,full|found⟩ := root_scan h pc q
  · refine ⟨t,n,path.run,path.price.le,path.transfer.1,.inl ⟨?_,h.move path⟩⟩
    unfold JoinSweep.AtFull at full
    rw [full,Batch.fullPC,LowerSeek.fullIndex,LowerSeek.matchedIndex]
    split <;> rfl
  have z := h.move path
  have eq : t.getReg .x4 = t.getReg .x6 := by rw [found.frame,z.mode.root];rfl
  have branch := OwnerMatched.root (.lower (LowerFrames.site l)) found.pc eq
  rw [batch_offer] at branch
  let u := t.setPC (parent l).base
  have jump : JoinSweep.Physical.Path l q 1 t u 0 := .quiet z.state branch ⟨fun _ _ => rfl,rfl⟩
  have run := path.trans jump
  have live := h.move run
  have stop : Stop p l u := live.state.graph.stop p live.ctrl rfl found.left found.right
  exact ⟨u,_,run.run,run.price.le,run.transfer.1,.inr
    ⟨stop,live.pos,fun _ again => live.back again eq⟩⟩

#print axioms physical_seek
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
