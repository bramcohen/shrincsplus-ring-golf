import Uniform2752JoinTipPrefix

/-! Dispatch at seek. The nonroot, capacity and tip tests are the
actual machine tests on the current frame. This works for both the
lazy return and the mode-one batch loop. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Producer Body)
open Uniform2752.JoinClean (Value scan)
open LowerFrames (tipPC seekPC)
open TopHash (slot start triple modulus)
open HT3.Matched (Table old)
open JoinExtend (Records)
open RingRows (Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {s u t : MachineState} {n m : Nat} {p : Producer} {b : Body}

structure Same (s u : MachineState) : Prop where
  base : u.getReg .x4 = s.getReg .x4
  keep : TopSeek.Kept s u

theorem Same.mem (h : Same s u) (z : Word) : u.getMem z = s.getMem z :=
  congrFun h.keep.mem z

theorem Same.tip (h : Same s u) (r : TopHash.TipReady s) (input : Input s p b) :
    TopHash.TipReady u ∧ Input u p b := by
  have ptr : triple u = triple s := by rw [triple,triple,h.base,h.mem]
  have head : TopHash.header u = TopHash.header s := by
    rw [TopHash.header,TopHash.header,h.base,h.mem]
  have reg := h.keep.regs
  refine ⟨⟨⟨(reg _ (by decide)).trans r.mode,(reg _ (by decide)).trans r.src,
    (reg _ (by decide)).trans r.bytes,(reg _ (by decide)).trans r.dst,
    (reg _ (by decide)).trans r.radix⟩,h.base.symm ▸ r.nodeFrame,ptr.symm ▸ r.nodes⟩,?_⟩
  obtain ⟨a,c,d,e,f,g,i,j,k,l,o⟩ := input
  constructor <;> simp only [head,ptr,h.mem] <;> assumption

theorem Same.records {A : List Body} {read : Body → Value}
    (h : Same s u) (space : Table s n m) (prior : JoinExtend.Records s read A) :
    Table u n m ∧ JoinExtend.Records u read A := by
  have endEq : TopHash.slot u = TopHash.slot s := by rw [TopHash.slot,TopHash.slot,h.base,h.mem]
  have par : TopHash.parent u = TopHash.parent s := by rw [TopHash.parent,TopHash.parent,h.base,h.mem]
  have beginEq : start u = start s := by rw [start,start,h.base,h.mem]
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,space.fit,?_⟩,?_⟩
  · rw [h.base]; exact space.space.nodeFrame
  · rw [par]; exact space.space.parentFrame
  · rw [endEq]; exact space.space.dest
  · rw [h.base,endEq]; exact space.space.nodeBefore
  · rw [par,endEq]; exact space.space.parentBefore
  · rw [h.base,beginEq]; exact space.before
  · rw [beginEq]; exact space.aligned
  · rw [beginEq,endEq]; exact space.count
  · rw [modulus,par,h.mem]; exact space.modEq
  · intro i hi
    have addr : old u i = old s i := by rw [old,beginEq]; rfl
    simp only [JoinWrite.At,addr,h.mem]
    exact prior i hi

def changed := TopSeek.scratch ++ TopHash.clobber

structure Result (l : Layer) (s t : MachineState) (n : Nat) : Prop where
  pc : t.pc = OwnerMatched.destination (seekPC l) (matched l) (s.getReg .x7)
  base : t.getReg .x4 = s.getReg .x4
  regs : RegsPreserved changed s t
  startEq : start t = start s
  endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
  link : extractWord32 (t.getMem (TopHash.slot s+16)) 0 = BitVec.ofNat 32 n
  label : extractWord32 (t.getMem (TopHash.slot s+24)) 0 = 0
  keep : JoinExtend.Kept s t
  tree : t.getMem 0x2008 = s.getMem 0x2008
  count : (start t).toNat + 32*(n+1) = (TopHash.slot t).toNat

theorem Same.result {l : Layer} (h : Same s u) (out : Returned l u t n) : Result l s t n := by
  have endEq : TopHash.slot u = TopHash.slot s := by rw [TopHash.slot,TopHash.slot,h.base,h.mem]
  have beginEq : start u = start s := by rw [start,start,h.base,h.mem]
  refine ⟨out.pc.trans (by rw [h.keep.regs .x7 (by decide)]),
    (out.regs _ (by decide)).trans h.base,?_,out.startEq.trans beginEq,
    out.endEq.trans (by rw [endEq]),?_,?_,?_,out.tree.trans (h.mem _),out.count⟩
  · intro r hr
    simp only [changed,List.mem_append,not_or] at hr
    exact (out.regs _ hr.2).trans (h.keep.regs _ hr.1)
  · rw [← endEq,out.link]
  · rw [← endEq,out.label]
  · intro z hz ne away
    exact (out.keep z hz (by rw [h.base];exact ne) (by rw [endEq];exact away)).trans (h.mem z)

theorem dispatch {T : Tree} {f : Tree.Prepare} {q : Hash} {j cap : Nat} {l : Layer}
    (hl : T.layer = layer l) (shape : fits T.layer j (.leaf cap) = true)
    (unique : Uniform2752.JoinClean.Unique T f (table q) j (.leaf cap)) (room : n < cap)
    (pc : s.pc = seekPC l) (nr : TopSeek.root s = false)
    (nf : TopSeek.full s = false) (leaf : TopSeek.tip s = true)
    (ready : TopHash.TipReady s) (h : Table s n 1)
    (input : Input s (T.producer j) (firstBody f q j n))
    (prior : JoinExtend.Records s ((scan T f).read (table q) j) (entries T f q j n)) :
    ∃ t, Run q s t (blocks l) ∧ Result l s t n ∧
      JoinExtend.Records t ((scan T f).read (table q) j) (entries T f q j (n+1)) := by
  obtain ⟨u,path,here,base,keep⟩ := (LowerFrames.site l).seek pc
    ⟨ready.nodeFrame.align,ready.nodeFrame.hi⟩
  simp only [LowerSeek.seekPC,nr,nf,leaf,Bool.false_eq_true,if_false,if_true] at here
  have same : Same s u := ⟨base,keep⟩
  obtain ⟨r,data⟩ := same.tip ready input
  obtain ⟨space,records⟩ := same.records h prior
  obtain ⟨t,go,out,nextList⟩ := append_tip hl shape unique room here r space data records
  exact ⟨t,by simpa only [Nat.zero_add] using Run.trans (.steps path) go,same.result out,nextList⟩

#print axioms dispatch
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
