import Uniform2752JoinBatchGrid
import Uniform2752JoinBatchLinks
import Uniform2752JoinBatchFilter
import Uniform2752JoinBatchTip

/-! Execute the complete tip path, including the actual filter and
the descending cursor transfer. -/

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

open Signer.Scan.Attached.Route.LowerCall.Batch (Listed Grid)
open Uniform2752.Digest (Place)
variable {init : MachineState} {xs ys : List Nat}

theorem tip_finish (q : Hash) (lo : 2 ≤ i) (hi : i < count l) (cut : count l/2 ≤ i)
    (size : delivered init l i ≤ capacity l i)
    (cur : Focus s i) (row : RowFrame l i s) (full : delivered s l i = capacity l i)
    (pc : s.pc = seekPC l) (mode : s.getReg .x7 = 1) : SentTip q l init i s := by
  obtain ⟨lay,b⟩ := row.layout cur lo hi cut
  have site := LowerFrames.site l
  obtain ⟨u,go,jump,reg,keep⟩ := site.seek pc
    ⟨lay.ready.nodeFrame.align,lay.ready.nodeFrame.hi⟩
  have same : Same s u := ⟨reg,keep⟩
  have stop := (row.at_capacity hi ⟨pc,cur.frame⟩).mpr full
  have here : u.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)+60) := by
    rw [jump,LowerSeek.seekPC,lay.nonroot,stop]
    cases l <;> rfl
  have one : u.getReg .x7 = 1 := (keep.regs _ (by decide)).trans mode
  obtain ⟨first,num⟩ := row.pointers cur hi
  rw [full] at num
  have tip := same.output (b.tip lay num)
  rw [cur.address hi,first] at tip
  obtain ⟨t,path,out⟩ := OwnerBatch.finish_tip (.lower site) here (by rw [one];decide) tip
  obtain ⟨num',published⟩ := tip_result size tip out
  refine ⟨t,0,.steps (go.trans path),Nat.zero_le _,?_,num',_,published⟩
  have eq (r : Reg) (e : r ∉ [.x4,.x7,.x8,.x9,.x13,.x14,.x15])
      (h : r ∉ TopSeek.scratch) : t.getReg r = s.getReg r :=
    (out.regs r e).trans (keep.regs r h)
  refine ⟨?_,out.cursor,?_,eq _ (by decide) (by decide),eq _ (by decide) (by decide),
    eq _ (by decide) (by decide),⟨(eq _ (by decide) (by decide)).trans cur.ports.mode,
      (eq _ (by decide) (by decide)).trans cur.ports.src,
      (eq _ (by decide) (by decide)).trans cur.ports.bytes,
      (eq _ (by decide) (by decide)).trans cur.ports.dst,
      (eq _ (by decide) (by decide)).trans cur.ports.radix⟩,?_,?_⟩
  · rw [out.pc,out.regs .x6 (by decide)]
  · intro _
    rw [out.mode,one,ite_self]
  · have := tip.room
    have := tip.apart
    exact (out.mem 0x2008 (.inl (by change 0x2008+8 ≤ _;unfold base;omega))
      (.inl (by change 0x2008+8 ≤ _;unfold base at *;omega))).trans (same.mem _)
  · intro z valid _ frame sep
    have old : read u z = read s z := by
      rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,same.mem]
    apply Eq.trans _ old
    apply out.words _ valid <;> unfold buffer at * <;> omega

def RowStep (q : Hash) (l : Layer) (init : MachineState) (i : Nat) (s : MachineState) :=
  ∃ t k, Run q s t k ∧ k ≤ residual l init i ∧ Move l i s t ∧ Finished l init (i-1) t

theorem tip_step (q : Hash) (z : Live l init) (lo : 2 ≤ i) (hi : i < count l)
    (cut : count l/2 ≤ i) (cur : Cursor l init i s) (h : Finished l init i s) :
    RowStep q l init i s := by
  obtain ⟨row,num⟩ := current_frame z cur lo hi
  have focus : Focus s i := ⟨cur.frame,cur.root,cur.ports⟩
  have pc := cur.pc
  rw [entry,if_neg (by omega)] at pc
  have size := (z.state.rows i lo hi).size
  obtain ⟨t,k,path,bound,move,full,xs,pub⟩ := send_tip q lo hi cut
    (fun _ => tip_finish q lo hi cut size) focus row pc (cur.mode (by omega))
  rw [residual,num] at bound
  refine ⟨t,k,path,bound,move,h.push lo move ?_ pub⟩
  exact replace_row h.graph move hi (by omega) (by omega) (fun bad => False.elim (by omega))

theorem recovery_of_internal
    (internal : ∀ init, Live l init → ∀ i, 2 ≤ i → i < count l/2 →
      ∀ s, Cursor l init i s → Finished l init i s → RowStep q l init i s) (p : Place) :
    Signer.Scan.Attached.Route.LowerCall.PhysicalRecovery q p l (Live l) := by
  refine recovery_of_local ?_ p
  intro init z i lo hi s cur h
  by_cases cut : count l/2 ≤ i
  · exact tip_step q z lo hi cut cur h
  exact internal init z i lo (by omega) s cur h

#print axioms recovery_of_internal
end
end Alias29.U2752.JoinSweep.Physical
