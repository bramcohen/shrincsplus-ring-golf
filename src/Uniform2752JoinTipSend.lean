import Uniform2752JoinTipOutput

/-! Batch leaf handoff. The full list is emitted and filtered, with
one output pointer per replay entry and the value and TWIN words intact. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value scan)
open TopHash (start slot)
open TopBatch (read tips Output FinishedAt read_congr)
open TopSeek (loc)
open LowerFrames (seekPC)
open HT3.Matched (old)
open JoinExtend (Records)
open RingRows (Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {s u t : MachineState} {d n cap j : Nat} {q : Hash} {l : Layer}
  {T : Tree} {f : Tree.Prepare}

theorem Same.output {a x : Nat} (e : Same s u) (tip : TopBatch.Tip s x a n d) :
    TopBatch.Tip u x a n d :=
  ⟨⟨e.base.trans tip.base.ptr,tip.base.aligned,tip.base.bound⟩,
    by rw [e.base,e.keep.regs .x6 (by decide)];exact tip.notRoot,
    tip.lo,(read_congr e.keep.mem _).trans tip.left,(read_congr e.keep.mem _).trans tip.first,
    (read_congr e.keep.mem _).trans tip.last,(read_congr e.keep.mem _).trans tip.out,
    tip.align,tip.alignOut,tip.apart,tip.room,tip.limit⟩

def Values (t : MachineState) (a : Nat) (g : Body → Value) (A : List Body) :=
  ∀ i (hi : i < A.length),
    let p := TopBatch.w (a + 32*i)
    JoinWrite.At t p (g A[i]) ∧ extractWord32 (t.getMem (p+24)) 1 = 0

theorem kept {x y : Word} {A : List Body} {g : Body → Value}
    (b : Buffer s A.length d) (r : JoinExtend.Records s g A) (e : Same s u)
    (out : FinishedAt x y u t (s.getReg .x4).toNat (start s).toNat A.length d) :
    Values t (start s).toNat g A := by
  intro i hi
  have ptr : TopBatch.w ((start s).toNat + 32*i) = old s i := by
    rw [← show TopBatch.w (start s).toNat + BitVec.ofNat 64 (32*i) =
      TopBatch.w ((start s).toNat+32*i) from bv_ofNat_add _ _]
    simp [TopBatch.w,old]
  have lower := b.before
  have upper := b.room
  have limit := b.limit
  have pos : (old s i).toNat = (start s).toNat + 32*i := by
    rw [old,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have mem (z : Word) (hz : z.toNat ≤ 24) : t.getMem (old s i+z) = s.getMem (old s i+z) := by
    have eq : (old s i+z).toNat = (old s i).toNat + z.toNat := BitVec.toNat_add_of_lt (by omega)
    exact (out.mem _ (.inr (by omega)) (.inl (by omega))).trans (e.mem _)
  have zero := mem 0#64 (by decide)
  rw [BitVec.add_zero] at zero
  dsimp only
  rw [ptr,JoinWrite.At,zero,mem 8 (by decide),mem 24 (by decide)]
  exact r i hi

structure Sent (l : Layer) (s t : MachineState) (n d : Nat) : Prop where
  pc : t.pc = (if TopBatch.w ((s.getReg .x4).toNat-64) = s.getReg .x6 then
    loc (seekPC l) (matched l+79) else seekPC l)
  cursor : t.getReg .x4 = TopBatch.w ((s.getReg .x4).toNat-64)
  mode : t.getReg .x7 = 1
  regs : RegsPreserved changed s t
  startEq : read t (s.getReg .x4).toNat = (start s).toNat
  outEq : read t ((s.getReg .x4).toNat+48) = d
  complete : read t ((s.getReg .x4).toNat+44) = (start s).toNat + 32*n
  used : read t ((s.getReg .x4).toNat+52) = d+4*n
  data : TopBatch.Output t d (tips (start s).toNat n)
  mem : ∀ z : Word, (z.toNat+8 ≤ (s.getReg .x4).toNat+44 ∨ (s.getReg .x4).toNat+56 ≤ z.toNat) →
    (z.toNat+8 ≤ d ∨ d+4*n ≤ z.toNat) → t.getMem z = s.getMem z

theorem send (r : Live T f q l j cap cap s) (b : Buffer s cap d) :
    ∃ t k, Steps image s k k t ∧ k ≤ 25+13*cap ∧ Sent l s t cap d ∧
      Values t (start s).toNat ((scan T f).read (table q) j) (entries T f q j cap) := by
  have site := LowerFrames.site l
  obtain ⟨u,go,pc,base,keep⟩ := site.seek r.pc
    ⟨r.layout.ready.nodeFrame.align,r.layout.ready.nodeFrame.hi⟩
  have e : Same s u := ⟨base,keep⟩
  have full : TopSeek.full s = true := by simp [r.full]
  have here : u.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)+60) := by
    rw [pc,LowerSeek.seekPC,r.layout.nonroot,full]
    cases l <;> rfl
  have mode : u.getReg .x7 = 1 := (keep.regs _ (by decide)).trans r.mode
  have tip := e.output (b.tip r.layout r.count)
  have len : (entries T f q j cap).length = cap := by rw [entries,List.length_map,List.length_range]
  have room := b.room
  have limit := b.limit
  have flags := clear r.records b.aligned (by rw [len];omega)
  rw [len] at flags
  obtain ⟨t,k,path,bound,out,used,data⟩ := JoinFilter.finish_tip site here
    (by rw [mode];decide) tip (fun x hx => (read_congr keep.mem _).trans (flags x hx))
  refine ⟨t,_,go.trans path,?_,⟨?_,out.cursor,?_,?_,?_,?_,out.complete,used,data,?_⟩,?_⟩
  · simp only [TopSeek.seekCost,r.layout.nonroot,full,Bool.false_eq_true,if_false,if_true]
    omega
  · rw [out.pc,keep.regs .x6 (by decide)]
    rfl
  · rw [out.mode,mode,ite_self]
  · intro a ha
    simp only [changed,List.mem_append,not_or] at ha
    by_cases eq : a = .x7
    · subst a
      rw [out.mode,mode,ite_self,r.mode]
    refine (out.regs _ ?_).trans (keep.regs _ ha.1)
    intro bad
    apply ha.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
  · have := tip.base.bound
    have := tip.apart
    have := tip.room
    exact (out.words (s.getReg .x4).toNat ⟨tip.base.aligned,by omega⟩ (by omega) (by omega) (.inl (by omega))).trans tip.first
  · have := tip.base.bound
    have := tip.base.aligned
    have := tip.apart
    have := tip.room
    exact (out.words ((s.getReg .x4).toNat+48) ⟨by omega,by omega⟩ (by omega) (by omega) (.inl (by omega))).trans tip.out
  · exact fun z h1 h2 => (out.mem z h1 h2).trans (e.mem _)
  · exact kept (by rw [len];exact b) r.records e (by rw [len];exact out)

theorem batch (hl : T.layer = layer l) (shape : fits T.layer j (.leaf cap) = true)
    (unique : Uniform2752.JoinClean.Unique T f (table q) j (.leaf cap))
    (r : Live T f q l j cap n s) (le : n ≤ cap) (b : Buffer s cap d) :
    ∃ t, Run q s t ((cap-n)*blocks l) ∧
      (∃ v, Preserved s v ∧ Live T f q l j cap cap v ∧ Sent l v t cap d) ∧
      read t ((s.getReg .x4).toNat+44) = (start s).toNat + 32*cap ∧
      read t ((s.getReg .x4).toNat+52) = d+4*cap ∧
      TopBatch.Output t d (tips (start s).toNat cap) ∧
      Values t (start s).toNat ((scan T f).read (table q) j)
        (((scan T f).run (table q) j (.leaf cap)).batch) := by
  obtain ⟨v,run,keep,last,_⟩ := complete hl shape unique r le
  have moved := b.move r.layout keep (by rw [← r.count];omega)
  obtain ⟨t,k,go,_,out,values⟩ := send last moved
  refine ⟨t,run.trans (.steps go),⟨v,keep,last,out⟩,?_,?_,?_,?_⟩
  · rw [← keep.base,← keep.startEq];exact out.complete
  · rw [← keep.base];exact out.used
  · rw [← keep.startEq];exact out.data
  · rw [lists,← keep.startEq];exact values

#print axioms send
#print axioms batch
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
