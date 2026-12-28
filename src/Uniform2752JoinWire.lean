import Uniform2752JoinUse
import Uniform2752JoinProgress

/-! Lower internal HASH requests from real child records. Pointers
refer to the child's allocated list, not its output index. -/

namespace Alias29.U2752.JoinLive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body header)
open Uniform2752.JoinClean (Value pack scan decode)
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinStore
open JoinAction (Model Located slots)
open JoinRecover (Child PairAt)
open JoinBand (Data Band Stored)
open TopBatch (w)
open TopBatch.Next (Layout)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

local instance wireEq : DecidableEq Body := Classical.typeDecidableEq _

variable {g : TopBatch.Next.Layout}

structure Config (a : Model g) (q : Hash) where
  tree : Tree
  prepare : Tree.Prepare
  index : Nat
  inner : index < leaves tree.layer
  equation : a.value = (scan tree prepare).read (JoinWrite.table q) index
  left : Located g a.left
  right : Located g a.right
  alignL : a.left.start%8 = 0
  alignR : a.right.start%8 = 0

variable {s t : MachineState} {a : Model g} {q : Hash} {cfg : Config a q}

structure Wire (cfg : Config a q) (s : MachineState) : Prop where
  head : s.getMem (w (g.f+32)) =
    w (header (cfg.tree.producer cfg.index) (pack 0 0))
  tree : s.getMem 0x2008 = (cfg.tree.producer cfg.index).tree
  left : Data s a.left.start a.left.value (slots a.left)
  right : Data s a.right.start a.right.value (slots a.right)

private theorem cell {X : Type} [DecidableEq X] {A B : List X} {x : X}
    (hx : x ∈ A ++ B) (base : Nat) (p : Word) (addr : p.toNat = base+32*(cells A B).idxOf x) :
    ∃ (i : Nat) (hi : i < (cells A B).length), (cells A B)[i] = x ∧ p = w (base+32*i) := by
  have lt := List.idxOf_lt_length_iff.mpr (mem_cells.mpr hx)
  exact ⟨_,lt,List.getElem_idxOf lt,by rw [← addr];simp [TopBatch.w]⟩

theorem pointed {c : Child} {x : Body} {p : Word}
    (data : Data s c.start c.value (slots c)) (member : x ∈ c.first ++ c.batch)
    (addr : p.toNat = c.ref x) : JoinWrite.At s p (c.value x) := by
  obtain ⟨i,hi,eq,ptr⟩ := cell member c.start p addr
  rw [ptr,← eq]
  exact data i hi

theorem Wire.answer {x : Body} (h : Wire cfg s) (base : s.getReg .x4 = w g.f)
    (pair : PairAt a.left a.right x (s.getReg .x17) (s.getReg .x18)) :
    decode cfg.tree cfg.index (q (OwnerMatched.request s)) = a.value x := by
  obtain ⟨u,hu,v,hv,rfl,left,right⟩ := pair
  have xval := pointed h.left hu left
  have yval := pointed h.right hv right
  have hd : TopHash.header s = w (header (cfg.tree.producer cfg.index)
      (pack (a.left.value u) (a.right.value v))) := by
    rw [TopHash.header,base,show w g.f+32 = w (g.f+32) from bv_ofNat_add _ _]
    exact h.head
  rw [cfg.equation]
  exact Uniform2752.JoinWords.decoded cfg.tree cfg.prepare (fun z => q z) cfg.index _ _ _
    (JoinWrite.packet_eq hd h.tree xval yval)

#print axioms pointed
#print axioms Wire.answer
end
end Alias29.U2752.JoinLive
