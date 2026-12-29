import Uniform2752JoinRowDispatch

/-! A complete lazy append with the real return address and a graph
whose vertex counts agree with the installed END words. -/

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

structure State (l : Layer) (s : MachineState) : Prop where
  rows : Rows l s
  cursors : Cursors l s
  graph : Graph l (delivered s l) s

structure Sent (l : Layer) (i : Nat) (s t : MachineState) : Prop where
  write : Write s t
  pc : t.pc = loc (seekPC l) 18
  appended : Appended l i s t
  state : State l t

theorem State.send (st : State l s) (lo : 2 ≤ i) (hi : i < count l)
    (cur : Focus s i) (free : delivered s l i < capacity l i)
    (w : Write s t) (pc : t.pc = loc (seekPC l) 18)
    (g : Graph l (bump (delivered s l) i) t) : Sent l i s t := by
  have a := w.append lo hi cur st.rows free
  exact ⟨w,pc,a,a.rows,w.cursors lo hi cur (st.rows i lo hi) a st.cursors,a.graph g⟩

theorem State.tip (st : State l s) (q : Hash) (lo : 2 ≤ i) (hi : i < count l)
    (cur : Focus s i) (free : delivered s l i < capacity l i)
    (pc : s.pc = seekPC l) (mode : s.getReg .x7 = 0) (cut : count l/2 ≤ i) :
    ∃ t, Run q s t (blocks l) ∧ Sent l i s t := by
  have row := st.rows i lo hi
  obtain ⟨t,run,dst,w⟩ := dispatch_tip q lo hi cut cur row free pc mode
  refine ⟨t,run,st.send lo hi cur free w dst ?_⟩
  apply st.graph.tip hi (by omega) (by omega)
  intro z low far
  have := count_le l
  have addr := cur.address hi
  obtain ⟨first,num⟩ := row.pointers cur hi
  apply w.keep z (.inr (by omega))
  · intro e;rw [e] at low;unfold base at addr;omega
  · omega

theorem State.internal (st : State l s) (q : Hash) (lo : 2 ≤ i) (kids : 2*i+1 < count l)
    (cur : Focus s i) (free : delivered s l i < capacity l i)
    (pc : s.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l))) (mode : s.getReg .x7 = 0)
    (left : Point l (delivered s l) (2*i) (s.getReg .x17))
    (right : Point l (delivered s l) (2*i+1) (s.getReg .x18)) :
    ∃ t, Run q s t 1 ∧ Sent l i s t := by
  have hi : i < count l := by omega
  have lh : 2*i < count l := by omega
  obtain ⟨x,hx,ex,_⟩ := left.addr lh (st.graph.bound _ (by omega) lh)
  obtain ⟨y,hy,ey,_⟩ := right.addr kids (st.graph.bound _ (by omega) kids)
  obtain ⟨pair,table⟩ := st.rows.selected lo kids cur free ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
  obtain ⟨t,path,ins,a⟩ := JoinPick.issue_any q (.lower (LowerFrames.site l)) pc pair table
  have := count_le l
  have addr := cur.address hi
  have bound : (s.getReg .x4).toNat < 0xc0000 := by unfold base at addr;omega
  refine ⟨t,path,st.send lo hi cur free (.internal ins a) ?_ ?_⟩
  · rw [ins.pc,OwnerMatched.destination,mode,if_pos rfl]
  · exact st.graph.insert (by omega) bound hi (by omega) table
      ((st.rows i lo hi).pointers cur hi).1 ins left right kids

#print axioms State.tip
#print axioms State.internal
end
end Alias29.U2752.JoinSweep.Physical
