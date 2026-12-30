import HT3LaunchDrain2752

/-! Append a tip to a lazy list with n older records. The same
list length drives both the HASH nonce and the subsequent twin scan. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u v t : MachineState}
  {seed : BitVec 128} {ra sp a d : Word} {w : List Word} {j n : Nat}

structure AppendTip (m : Mode) (u : MachineState) (j : Nat) (a d : Word) (n : Nat) : Prop where
  pc : u.pc = seek m
  frame : u.getReg .x4 = addr j
  mode : u.getReg .x7 = 0
  nonroot : u.getReg .x4 ≠ u.getReg .x6
  left : field u 16 = 0
  room : (field u 4).ult (field u 8) = true
  parent : TopHash.parent u = addr (j/2)
  modulus : TopHash.modulus u = divisor 1
  start : TopHash.start u = a
  dest : TopHash.slot u = d
  entries : a.toNat + 32*n = d.toNat
  low : slotOK a
  high : slotOK d
  bounds : 2 ≤ j ∧ j < 824
  ready : TopHash.TipReady u
  space : TopHash.Space u

theorem AppendTip.nonce (b : AppendTip m u j a d n) : TopHash.nonce u = Frames.w n := by
  have eq := b.entries
  change (TopHash.slot u - TopHash.start u) >>> (5 : Nat) = _
  rw [b.dest,b.start]
  have diff : d - a = Frames.w (32*n) := by
    rw [BitVec.sub_eq_iff_eq_add,BitVec.add_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega),eq]
  apply BitVec.eq_of_toNat_eq
  rw [diff,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Frames.w,Frames.w,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

structure Offered (m : Mode) (h : Hash) (u v : MachineState) (j : Nat)
    (a d : Word) (n : Nat) : Prop where
  input : AppendTip m u j a d n
  pc : v.pc = seek m + 0x238
  frame : v.getReg .x4 = addr j
  mode : v.getReg .x7 = 0
  slot : v.getReg .x8 = d
  cursor : v.getReg .x16 = a
  record : JoinedRecord v d (Frames.w n) 0 (tipAnswer h u) 1
  regs : ∀ i ∈ Reg.x2 :: FirstEntry.persistent, v.getReg i = u.getReg i
  tree : v.getMem 0x2008 = u.getMem 0x2008
  keep : ∀ q : Word, (q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) →
    (q.toNat < d.toNat ∨ d.toNat + 32 ≤ q.toNat) → v.getMem q = u.getMem q
  trace : ∃ t, Steps m.image u 6 6 t ∧ t.pc = rightPC m ∧ Kept u t ∧
    TopHash.tipWords t = TopHash.tipWords u ∧ Runs m h t v 62 209 1 ∧
    TopHash.Saved t v (tipAnswer h u) (Frames.w n) 0 1

theorem AppendTip.offer (b : AppendTip m u j a d n) (h : Hash) :
    ∃ v, Runs m h u v 68 215 1 ∧ Offered m h u v j a d n := by
  have rootTest : root u = false := by simp [root,b.nonroot]
  have free : full u = false := by rw [full,b.room]; rfl
  have span := b.ready.nodeFrame
  obtain ⟨t,run,pc,pos,k⟩ := TopSeek.seek (seek_code m) b.pc ⟨span.align,span.hi⟩
  simp only [seekPC,seekCost,rootTest,free,Bool.false_eq_true,if_false] at run pc
  rw [TopSeek.tip,b.left] at pc
  have here : t.pc = rightPC m := pc.trans (by cases m <;> rfl)
  have read (q : Word) : t.getMem q = u.getMem q := congrFun k.mem q
  have triple : TopHash.triple t = TopHash.triple u := by rw [TopHash.triple,pos,read]; rfl
  have parent : TopHash.parent t = TopHash.parent u := by rw [TopHash.parent,pos,read]; rfl
  have slot : TopHash.slot t = TopHash.slot u := by rw [TopHash.slot,pos,read]; rfl
  have nonce : TopHash.nonce t = TopHash.nonce u := by simp only [TopHash.nonce,pos,read]
  have words : TopHash.tipWords t = TopHash.tipWords u := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 =>
      simp only [TopHash.tipWords,TopHash.tipHeader,TopHash.header,nonce,pos,triple,read]
  have ports := b.ready
  have ready : TopHash.TipReady t :=
    ⟨⟨(k.regs _ (by decide)).trans ports.mode,(k.regs _ (by decide)).trans ports.src,
      (k.regs _ (by decide)).trans ports.bytes,(k.regs _ (by decide)).trans ports.dst,
      (k.regs _ (by decide)).trans ports.radix⟩,pos.symm ▸ span,triple.symm ▸ ports.nodes⟩
  have room : TopHash.Space t := by
    refine ⟨ready.nodeFrame,parent.symm ▸ b.space.parentFrame,slot.symm ▸ b.space.dest,?_,?_⟩
    · rw [pos,slot]; exact b.space.nodeBefore
    · rw [parent,slot]; exact b.space.parentBefore
  have mod : TopHash.modulus t = divisor 1 := by rw [TopHash.modulus,parent,read]; exact b.modulus
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signerLegacy
  have sim := ready.saved code here room (m := 1) (by unfold Fits; decide) mod
  rw [words,nonce,b.nonce] at sim
  obtain ⟨v,path,dest,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨62,209,1,1⟩)
    (P := fun v r => v.pc = rightPC m + 308 ∧ TopHash.Saved t v r (Frames.w n) 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have tail : Runs m h t v 62 209 1 := path
  obtain ⟨p,out,same,e⟩ := saved
  have actual := same.trans (slot.trans b.dest)
  have start : TopHash.start p = a := by
    rw [TopHash.start,out.regs _ (by decide),out.mem _ (.inr room.nodeFrame.lo),pos,read]
    exact b.start
  have record : JoinedRecord v d (Frames.w n) 0 (tipAnswer h u) 1 := by
    rw [← actual]
    exact ⟨e.lo,e.hi,e.left,e.right,e.label,e.twin⟩
  refine ⟨v,LeafAll.join (LeafAll.steps run) tail,b,dest.trans (by cases m <;> rfl),
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans (pos.trans b.frame)),
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans ((k.regs _ (by decide)).trans b.mode)),
    e.out.trans actual,e.scan.trans start,record,?_,?_,?_,t,run,here,k,words,tail,p,out,same,e⟩
  · intro i hi
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans (k.regs _ (by decide)))
  · exact (e.mem _ (.inl (by rw [same]; exact lt_of_lt_of_le (by decide) room.dest.lo))).trans
      (out.tree.trans (read _))
  · intro q away far
    exact (e.mem q (by rw [actual]; exact far)).trans ((out.mem q away).trans (read q))

theorem Offered.layout (b : Offered m h u v j a d n) : TopTwins.Layout v n := by
  have lo := b.input.low.1
  have bounds := b.input.bounds
  have node := frame_bounds (j := j) (by omega) bounds.2
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [b.cursor,b.slot,b.frame]
  exacts [b.input.low.2.2,b.input.entries,(slot_span b.input.high).hi,node.1.align,by
    have cap := node.2
    omega]

#print axioms AppendTip.nonce
#print axioms AppendTip.offer
#print axioms Offered.layout
end Alias29.U2752.HT3.Launch.Group
