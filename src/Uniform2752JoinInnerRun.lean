import Uniform2752JoinInnerUpdate
import Uniform2752JoinLazyRow

/-! A real nonroot lazy row, from the child pointers in this frame
and the delivered counts in the two child frames. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w read)
open JoinLoop (fieldNat)
open Signer.Scan.RingRows (Run)
open TopSeek (loc field)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j m n u v blocks : Nat} {g : TopBatch.Next.Layout}
  {l r : Shape} {out xs : List Pair}

theorem inner_run (allSaved : AllSaved plan a q s T f)
    (h : Match g T f (JoinWrite.table q) j m n l r)
    (shape : fits T.layer j (.join m n g.cap l r) = true)
    (inner : j < leaves T.layer)
    (idx : AtIndex a j g) (low : 2 ≤ j) (high : 2*j+1 < count a)
    (childEq : plan.child j = h.node.output g.a)
    (label : plan.label j = modulus a (j/2))
    (price : plan.charge j = (slots (h.node.output g.a)).length - out.length)
    (left : plan.child (2*j) = h.node.left.output u) (lm : plan.label (2*j) = m)
    (right : plan.child (2*j+1) = h.node.right.output v) (rm : plan.label (2*j+1) = m)
    (bounds : HT3.Loop.Bounds g (base (j/2)) (modulus a (j/2)))
    (tree : s.getMem 0x2008 = (T.producer j).tree)
    (fixed : Fixed s a j
      (w (Uniform2752.JoinPackets.header (T.producer j) (Uniform2752.JoinClean.pack 0 0))))
    (parked : Parked s (base j) (h.node.left.output u) (h.node.right.output v)
      m (capacity a j) (start a j) (modulus a (j/2))
      (h.node.output g.a).value out)

    (frame : s.getReg .x4 = w (base j)) (root : s.getReg .x6 = 0x92040)
    (mode : s.getReg .x7 = 0) (ports : TopHash.Ports s)
    (free : out.length < capacity a j)
    (leftCount : (fieldNat s 0+2)/2 ≤ delivered s a (2*j))
    (rightCount : (fieldNat s 0+1)/2 ≤ delivered s a (2*j+1))
    (row : JoinPick.Have (seekPC a) s
      (JoinPick.test (h.node.left.output u) (h.node.right.output v) m)
      (h.node.left.output u).first.length (h.node.right.output v).first.length
      g.cap out) :
    ∃ t blocks, Run q s t blocks ∧ Changed plan a q s t T f j blocks blocks ∧
      JoinPick.Stable s t (start a j) (capacity a j) ∧
      ((blocks = 0 ∧ t.pc = seekPC a ∧ fieldNat t 0 = fieldNat s 0+1 ∧ fieldNat t 1 = 0) ∨
       (blocks = 1 ∧ t.pc = loc (seekPC a) 18 ∧ fieldNat t 0 = fieldNat s 0 ∧ fieldNat t 1 ≠ 0)) := by
  have hi : j < count a := by omega
  have := count_le a
  have ctl := fixed.at_frame frame root mode ports low hi tree
  have dx := (allSaved (2*j) (by omega) (by omega)).state.expose
  have py := (allSaved (2*j+1) (by omega) high).state.expose
  rw [left,lm] at dx
  rw [right,rm] at py
  have kids : field s 16 = w (base (2*j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [heap_field frame (by omega),fixed.kids,TopBatch.small (by unfold base;omega)]
  have pos : (s.getReg .x4).toNat = base j := by rw [frame,TopBatch.small (by unfold base;omega)]
  have pre := (parked_iff pos (by unfold base;omega) (by unfold base;omega)).mp parked
  rw [← idx.slots,← idx.cap] at ctl pre
  have ready : JoinPick.LazyRow (h.job u v (modulus a (j/2)) inner) s := by
    refine ⟨ctl,?_,?_,dx.beyond (by omega) frame (by omega),py.beyond high frame (by omega),
      row.drawn,row.sibling,row.step,row.bit⟩
    · rw [kids];exact dx.available (by omega) leftCount
    · rw [kids,next_frame];exact py.available high rightCount
  obtain ⟨t,k,ys,path,st,post,len,exit⟩ := ready.run (LowerFrames.site a) row.pc pre
    (by change out.length < g.cap;rw [idx.cap];exact free) row.pending
  change JoinPick.Stable s t g.a g.cap at st
  have later : (t.getReg .x4).toNat = base j := by rw [st.frame,pos]
  have park := (parked_iff later (by unfold base;omega) (by unfold base;omega)).mpr post
  change Parked t (base j) _ _ _ g.cap g.a _ _ ys at park
  rw [idx.slots,idx.cap] at park
  have result := inner_update allSaved h shape inner idx low high childEq label price left lm
    right rm bounds tree fixed parked frame st park len
  rw [idx.slots,idx.cap] at st
  exact ⟨t,k,path,result,st,exit⟩

#print axioms inner_run
end
end Alias29.U2752.JoinSweep
