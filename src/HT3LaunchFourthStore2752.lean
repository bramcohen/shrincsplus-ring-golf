import HT3LaunchFourth2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (divisor)
open TopSeek
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {s t v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

structure FreshTip (m : Mode) (v : MachineState) (node par buf head dest : Word) : Prop where
  pc : v.pc = seek m
  frame : v.getReg .x4 = node
  nonroot : v.getReg .x4 ≠ v.getReg .x6
  left : field v 16 = 0
  room : (field v 4).ult (field v 8) = true
  triple : TopHash.triple v = buf
  header : TopHash.header v = head
  parent : TopHash.parent v = par
  start : TopHash.start v = dest
  slot : TopHash.slot v = dest
  modulus : TopHash.modulus v = divisor 1
  ready : TopHash.TipReady v
  space : TopHash.Space v

variable {node par buf head dest : Word}

theorem FreshTip.nonce (a : FreshTip m v node par buf head dest) : TopHash.nonce v = 0 := by
  change (TopHash.slot v - TopHash.start v) >>> (5 : Nat) = 0
  rw [a.slot,a.start,BitVec.sub_self]
  rfl

theorem FreshTip.enter (a : FreshTip m v node par buf head dest) :
    ∃ t, Steps m.image v 6 6 t ∧ t.pc = rightPC m ∧ t.getReg .x4 = node ∧
      Kept v t ∧ TopHash.TipReady t ∧ TopHash.Space t ∧
      TopHash.modulus t = divisor 1 ∧ TopHash.nonce t = 0 ∧ TopHash.tipWords t = TopHash.tipWords v := by
  have code : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  have hf : root v = false := by simp [root,a.nonroot]
  have free : TopSeek.full v = false := by rw [TopSeek.full,a.room]; rfl
  have frame := a.ready.nodeFrame
  obtain ⟨t,run,pc,pos,k⟩ := TopSeek.seek code a.pc ⟨frame.align,frame.hi⟩
  simp only [seekPC,seekCost,hf,free,Bool.false_eq_true,if_false] at run pc
  rw [TopSeek.tip,a.left] at pc
  have eq (p : Word) : t.getMem p = v.getMem p := congrFun k.mem p
  have triple : TopHash.triple t = TopHash.triple v := by rw [TopHash.triple,pos,eq]; rfl
  have parent : TopHash.parent t = TopHash.parent v := by rw [TopHash.parent,pos,eq]; rfl
  have slot : TopHash.slot t = TopHash.slot v := by rw [TopHash.slot,pos,eq]; rfl
  have same : TopHash.nonce t = TopHash.nonce v := by simp only [TopHash.nonce,pos,eq]
  have ports := a.ready
  refine ⟨t,run,pc.trans (by cases m <;> rfl),pos.trans a.frame,k,
    ⟨⟨(k.regs _ (by decide)).trans ports.mode,(k.regs _ (by decide)).trans ports.src,
      (k.regs _ (by decide)).trans ports.bytes,(k.regs _ (by decide)).trans ports.dst,
      (k.regs _ (by decide)).trans ports.radix⟩,pos.symm ▸ frame,triple.symm ▸ ports.nodes⟩,
    ?_,?_,same.trans a.nonce,?_⟩
  · refine ⟨pos.symm ▸ frame,parent.symm ▸ a.space.parentFrame,slot.symm ▸ a.space.dest,?_,?_⟩
    · rw [pos,slot]; exact a.space.nodeBefore
    · rw [parent,slot]; exact a.space.parentBefore
  · rw [TopHash.modulus,parent,eq]; exact a.modulus
  · funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 =>
      simp only [TopHash.tipWords,TopHash.tipHeader,TopHash.header,same,pos,triple,eq]

theorem FourthSeek.fresh (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    FreshTip m v (addr 515) (addr 257) 0x800d8 0x33100 0x4bbf88 := by
  obtain ⟨ref,_,_,ports,x,y,heap,keep⟩ := a.installed r
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (safe : installedWord (addr i + alignToDword (BitVec.ofNat 64 off)) ∧
        addr i + alignToDword (BitVec.ofNat 64 off) ≠ addr 514 ∧
        addr i + alignToDword (BitVec.ofNat 64 off) ≠ addr 257 + 24) :
      word v (addr i) off = (y.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,keep _ safe.1 safe.2.1 safe.2.2]
  have leaf := heap.readback 515 (by decide) (by decide)
  have par := heap.readback 257 (by decide) (by decide)
  have get (i : Nat) := rd 515 i (by decide)
  have list : ((Frames.lists 515).truncate 32).zeroExtend 64 = 0x4bbf88 := by decide +kernel
  have triple : TopHash.triple v = 0x800d8 := by
    rw [TopHash.triple,a.frame]
    exact (get 40 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (leaf.triple (by decide)))
  have parent : TopHash.parent v = addr 257 := by
    rw [TopHash.parent,a.frame]
    exact (get 20 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) leaf.parent)
  have slot : TopHash.slot v = 0x4bbf88 := by
    rw [TopHash.slot,a.frame]
    exact (get 4 (by unfold installedWord thirdSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) leaf.finish).trans list)
  have span : TopHash.Span (v.getReg .x4) 64 := by rw [a.frame]; constructor <;> decide
  refine ⟨a.pc,a.frame,by rw [a.frame,ref]; decide,?_,?_,triple,?_,parent,?_,slot,?_,
      ⟨ports,span,?_⟩,⟨span,?_,?_,?_,?_⟩⟩
  · rw [field,a.frame]
    exact (get 16 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) leaf.left)
  · rw [field,field,a.frame,get 4 (by unfold installedWord thirdSafe; decide),
      get 8 (by unfold installedWord thirdSafe; decide)]
    rw (config := { transparency := .default }) [leaf.finish,leaf.limit]
    decide +kernel
  · rw [TopHash.header,a.frame,keep _ (by unfold installedWord thirdSafe; decide) (by decide) (by decide)]
    exact leaf.header
  · rw [TopHash.start,a.frame]
    exact (get 0 (by unfold installedWord thirdSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) leaf.start).trans list)
  · rw [TopHash.modulus,parent]
    exact (rd 257 12 (by decide) (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) par.modulus)
  · rw [triple]; constructor <;> decide
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [a.frame,slot]; decide
  · rw [parent,slot]; decide
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.JoinLabel (Fits)
open TopSeek (Kept)
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

variable {node par buf head dest : Word}

structure TipRecord (u : MachineState) (dest : Word) (a : BitVec 256) : Prop where
  lo : u.getMem dest = a.extractLsb' 0 64
  hi : u.getMem (dest + 8) = TopHash.high a
  value : (u.getMem dest).toNat + 2^64 * (u.getMem (dest + 8)).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120
  left : extractWord32 (u.getMem (dest + 16)) 0 = 0
  right : extractWord32 (u.getMem (dest + 16)) 1 = 0
  label : (extractWord32 (u.getMem (dest + 24)) 0).toNat = 0
  twin : extractWord32 (u.getMem (dest + 24)) 1 = 0

structure FreshEntry (m : Mode) (h : Hash) (v u : MachineState)
    (node dest : Word) (a : BitVec 256) : Prop where
  pc : u.pc = seek m + 0x238
  frame : u.getReg .x4 = node
  slot : u.getReg .x8 = dest
  cursor : u.getReg .x16 = dest
  record : TipRecord u dest a
  regs : ∀ i ∈ Reg.x2 :: Reg.x7 :: FirstEntry.persistent, u.getReg i = v.getReg i
  tree : u.getMem 0x2008 = v.getMem 0x2008
  keep : ∀ p : Word, (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) →
    (p.toNat < dest.toNat ∨ dest.toNat + 32 ≤ p.toNat) → u.getMem p = v.getMem p
  trace : ∃ t, Steps m.image v 6 6 t ∧ t.pc = rightPC m ∧ Kept v t ∧
    TopHash.tipWords t = TopHash.tipWords v ∧ Runs m h t u 62 209 1 ∧
    TopHash.Saved t u a 0 0 1

theorem FreshTip.save (tip : FreshTip m v node par buf head dest) (h : Hash) :
    ∃ u, Runs m h v u 68 215 1 ∧
      FreshEntry m h v u node dest (h (TopHash.packet (TopHash.tipWords v))) := by
  obtain ⟨t,steps,pc,ptr,kept,ready,room,modulus,nonce,words⟩ := tip.enter
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signerLegacy
  have sim := ready.saved code pc room (m := 1) (by unfold Fits; decide) modulus
  rw [words,nonce] at sim
  obtain ⟨u,path,here,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨62,209,1,1⟩)
    (P := fun u a => u.pc = rightPC m + 308 ∧ TopHash.Saved t u a 0 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t u 62 209 1 := path
  obtain ⟨w,out,slot,e⟩ := saved
  have frame := ptr.trans tip.frame.symm
  have eq (p : Word) : t.getMem p = v.getMem p := congrFun kept.mem p
  have pos : TopHash.slot w = dest := by
    rw [slot,TopHash.slot,frame,eq]; exact tip.slot
  have start : TopHash.start w = dest := by
    rw [TopHash.start,out.regs _ (by decide),out.mem _ (.inr room.nodeFrame.lo),frame,eq]
    exact tip.start
  have lo := e.lo
  have hi := e.hi
  have val := e.value
  have lab := e.label
  have twin := e.twin
  have left := e.left
  have right := e.right
  rw [pos] at lo hi val lab twin left right
  rw [Nat.mod_one] at lab
  refine ⟨u,LeafAll.join (LeafAll.steps steps) run,here.trans (by cases m <;> rfl),
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans ptr),
    e.out.trans pos,e.scan.trans start,⟨lo,hi,val,left,right,lab,twin⟩,?_,?_,?_,
    t,steps,pc,kept,words,run,w,out,slot,e⟩
  · intro reg hr
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans (kept.regs _ (by decide)))
  · exact (e.mem _ (.inl (by rw [slot]; exact lt_of_lt_of_le (by decide) room.dest.lo))).trans
      (out.tree.trans (eq _))
  · intro p away far
    exact (e.mem p (by rw [pos]; exact far)).trans ((out.mem p away).trans (eq p))

def fourthWords (s : MachineState) : Nat → Word
  | 0 => 0x33100 ||| (s.getMem 0x800e8 <<< (40 : Nat)) |||
      (s.getMem 0x80100 <<< (41 : Nat)) ||| (s.getMem 0x80118 <<< (42 : Nat))
  | 1 => s.getMem 0x2008
  | 2 => s.getMem 0x800d8
  | 3 => s.getMem 0x800e0
  | 4 => s.getMem 0x800f0
  | 5 => s.getMem 0x800f8
  | 6 => s.getMem 0x80108
  | 7 => s.getMem 0x80110
  | _ => 0

def fourthAnswer (h : Hash) (s : MachineState) := h (TopHash.packet (fourthWords s))

theorem FourthSeek.words (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    TopHash.tipWords v = fourthWords s := by
  have tip := a.fresh r
  have mem (p : Word) (safe : thirdSafe p ∧ p ≠ addr 514 ∧ p ≠ addr 257 + 24) :
      v.getMem p = s.getMem p := a.keep p safe.1 safe.2.1 safe.2.2
  funext i
  match i with
  | 0 =>
    rw [TopHash.tipWords,TopHash.tipHeader,tip.header,tip.nonce,tip.triple,
      mem _ (by unfold thirdSafe; decide),mem _ (by unfold thirdSafe; decide),
      mem _ (by unfold thirdSafe; decide)]
    rfl
  | 1 => exact a.tree
  | 2 | 3 | 4 | 5 | 6 | 7 =>
    rw [TopHash.tipWords,tip.triple,mem _ (by unfold thirdSafe; decide)]
    rfl
  | _+8 => rfl

theorem FourthSeek.entry (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    ∃ u, Runs m h v u 68 215 1 ∧
      FreshEntry m h v u (addr 515) 0x4bbf88 (fourthAnswer h s) := by
  have run := (a.fresh r).save h
  rw [a.words r] at run
  exact run
end
#print axioms FreshTip.save
#print axioms FourthSeek.words
#print axioms FourthSeek.entry
end Alias29.U2752.HT3.Launch
