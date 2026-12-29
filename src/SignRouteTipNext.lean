import SignRouteTipSibling
import SignRouteTipDraw

/-! Reduce the next tip using leaf one's nine exported words and the
tree index from the original leaf return. The new list is empty. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut choose w)
open TopSeek (word)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y : MachineState} {h : Hash} {a : BitVec 256}

private def reserved (l : Layer) : Nat → Nat
  | 0 => 0
  | j+1 => reserved l j + LowerFrames.capacity l j

private theorem location {j : Nat} (hj : j ≤ LowerFrames.count l) :
    (LowerFrames.lists l j).toNat = 0xc0000 + 72 * reserved l j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [LowerFrames.list_step hj,ih (by omega),reserved]
    omega

/-- Both inserted records end below the mark buffers. The general
list arena bound alone would only put them below the image data. -/
theorem first_slots (l : Layer) :
    (headSlot l).toNat + 32 ≤ (LowerFrames.lists l (cut l + 1)).toNat ∧
    (LowerFrames.lists l (cut l + 1)).toNat + 32 ≤ 0x800000 := by
  have bound : cut l < LowerFrames.count l := by cases l <;> decide
  constructor
  · have := LowerFrames.cap_pos (by cases l <;> decide) bound
    rw [headSlot,LowerFrames.list_step bound]
    omega
  · rw [location bound]
    cases l <;> decide +kernel

theorem Second.fixed (next : Second l z v) (saved : Saved l a t z)
    (x : Word) (hx : x.toNat < 0x92000 ∨ 0x800000 ≤ x.toNat) :
    v.getMem x = t.getMem x := by
  obtain ⟨gap,stop⟩ := first_slots l
  have lo := (head_span l).1
  refine (next.mem _ ?_).trans (saved.mem _ ?_ (by omega))
  all_goals rintro rfl; cases l <;> exact absurd hx (by decide)

theorem Second.triple_ptr (next : Second l z v) : TopHash.triple v = 0x80048 := by
  rw [TopHash.triple,next.node]
  exact next.triple

theorem Second.nonce (next : Second l z v) : TopHash.nonce v = 0 := by
  have eq := next.empty
  simp only [word,show alignToDword (w 4) = 0#64 from rfl,
    show alignToDword (w 0) = 0#64 from rfl,BitVec.add_zero] at eq
  change (extractWord32 (v.getMem (siblingPtr l)) 1).zeroExtend 64 =
    (extractWord32 (v.getMem (siblingPtr l)) 0).zeroExtend 64 at eq
  rw [TopHash.nonce,next.node]
  change ((extractWord32 (v.getMem (siblingPtr l)) 1).zeroExtend 64 -
    (extractWord32 (v.getMem (siblingPtr l)) 0).zeroExtend 64) >>> (5 : Nat) = 0
  rw [eq,BitVec.sub_self]
  rfl

theorem Second.ready (next : Second l z v) (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) : TopHash.TipReady v := by
  have reg (j : Reg) (x : j ∉ TopSeek.scratch) (y : j ∉ [.x8,.x9,.x16,.x19]) :=
    (next.regs j x).trans (saved.regs j y)
  refine ⟨⟨(reg _ (by decide) (by decide)).trans out.parsed.mode,
    (reg _ (by decide) (by decide)).trans out.parsed.src,
    (reg _ (by decide) (by decide)).trans out.parsed.len,
    (reg _ (by decide) (by decide)).trans out.parsed.dst,
    (reg _ (by decide) (by decide)).trans out.parsed.radix⟩,?_,?_⟩
  · rw [next.node]
    constructor <;> cases l <;> decide
  · rw [next.triple_ptr]
    constructor <;> decide

def secondLimb (u : MachineState) (j : Nat) := u.getMem (0x80048 + w (8*j))

def secondHeader (l : Layer) (limb : Nat → Word) : Word :=
  choose l 0x10100 0x11100 0x12100 ||| (limb 2 <<< (40 : Nat)) |||
    (limb 5 <<< (41 : Nat)) ||| (limb 8 <<< (42 : Nat))

def secondWords (l : Layer) (index : Word) (limb : Nat → Word) : Nat → Word
  | 0 => secondHeader l limb
  | 1 => index
  | 2 => limb 0
  | 3 => limb 1
  | 4 => limb 3
  | 5 => limb 4
  | 6 => limb 6
  | 7 => limb 7
  | _ => 0

def secondResult (l : Layer) (h : Hash) (index : Word) (limb : Nat → Word) :=
  reply l h (secondHeader l limb) index (h (TopHash.packet (secondWords l index limb)))

def secondAnswer (l : Layer) (h : Hash) (u : MachineState) :=
  secondResult l h (u.getMem 0xb2008) (secondLimb u)

theorem Second.index (next : Second l z v) (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) : v.getMem 0x2008 = u.getMem 0xb2008 :=
  (next.fixed saved _ (by decide)).trans out.index

theorem Second.limb (next : Second l z v) (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : Initial l r u s) (j : Nat) (hj : j < 9) :
    secondLimb v j = secondLimb u j := by
  let x := 0x80048 + w (8*j)
  have b : 0x80000 ≤ x.toNat ∧ x.toNat < 0x92000 := by
    unfold x
    interval_cases j <;> decide
  refine (next.fixed saved x (.inl b.2)).trans ((out.mem _ (.inr (by omega))).trans
    (init.ready.mem _ ?_ ?_ (.inl (by unfold LowerFrames.base; omega))))
  all_goals generalize x = q at *; rintro rfl; exact absurd b (by decide)

theorem Second.words (next : Second l z v) (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : Initial l r u s) :
    TopHash.tipWords v = secondWords l (u.getMem 0xb2008) (secondLimb u) := by
  have eq := next.limb saved out init
  funext j
  match j with
  | 0 =>
    change TopHash.tipHeader v = secondHeader l _
    rw [TopHash.tipHeader,TopHash.header,next.node,next.tag,next.nonce,
      show (0 : Word) <<< (33 : Nat) = 0#64 by rfl,BitVec.or_zero,next.triple_ptr,
      secondHeader,←eq 2 (by decide),←eq 5 (by decide),←eq 8 (by decide)]
    rfl
  | 1 => exact next.index saved out
  | 2 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 0 (by decide)
  | 3 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 1 (by decide)
  | 4 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 3 (by decide)
  | 5 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 4 (by decide)
  | 6 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 6 (by decide)
  | 7 => rw [TopHash.tipWords,next.triple_ptr]; exact eq 7 (by decide)
  | _+8 => rfl

/-- The sibling result immediately before insertion. The parent cursor
and step still point at the draw that descended to this frame. -/
structure Sibling (h : Hash) (l : Layer) (u v y : MachineState) : Prop where
  parsed : Parsed l y (secondAnswer l h u)
  nonce : y.getReg .x17 = 0
  node : y.getReg .x4 = siblingPtr l
  batch : y.getReg .x7 = 0
  index : y.getMem 0x2008 = u.getMem 0xb2008
  step : word y (parentPtr l) 24 = 1
  cursor : word y (parentPtr l) 28 = 0
  frame : TopHash.Frame v y

theorem Second.reduce_exact (next : Second l z v) (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : Initial l r u s) :
    ∃ y, LowerLeaf.Exact h v y (drawSteps l) (drawCycles l) (blocks l) ∧ Sibling h l u v y := by
  obtain ⟨y,path,parsed,nonce,frame⟩ := Draw.run_exact h next.pc (next.ready saved out)
  have words := next.words saved out init
  have tag : TopHash.tipHeader v = secondHeader l (secondLimb u) := congrFun words 0
  have index := next.index saved out
  rw [Draw.answer,tag,index,words] at parsed
  have mode := (next.regs .x7 (by decide)).trans ((saved.regs _ (by decide)).trans out.batch)
  refine ⟨y,path,parsed,nonce.trans next.nonce,(frame.regs _ (by decide)).trans next.node,
    (frame.regs _ (by decide)).trans mode,frame.tree.trans index,?_,?_,frame⟩
  · rw [word,frame.mem _ (by cases l <;> decide)]
    exact next.step
  · rw [word,frame.mem _ (by cases l <;> decide)]
    exact next.cursor

theorem Second.reduce (next : Second l z v) (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : Initial l r u s) :
    ∃ y, Run h v y (blocks l) ∧ Sibling h l u v y := by
  obtain ⟨y,path,sibling⟩ := next.reduce_exact saved out init
  exact ⟨y,path.ring,sibling⟩

theorem Sibling.transfer (sib : Sibling h l u v y) : Transfer v y := by
  refine ⟨sib.frame.regs _ (by decide),sib.frame.mem _ (by decide),
    sib.frame.mem _ (by decide),?_⟩
  intro x safe
  unfold Safe at safe
  exact sib.frame.mem _ (by omega)

theorem two_tips (h : Hash) (init : Initial l r u s) :
    ∃ t z v y, Run h s y (blocks l + blocks l) ∧ Landed h l u s t ∧
      Saved l (firstAnswer l h u) t z ∧ Second l z v ∧ Sibling h l u v y := by
  obtain ⟨t,z,v,path,out,saved,next⟩ := second_tip h init
  obtain ⟨y,run,sib⟩ := next.reduce saved out init
  exact ⟨t,z,v,y,path.trans run,out,saved,next,sib⟩

#print axioms first_slots
#print axioms Second.words
#print axioms Second.reduce_exact
#print axioms Second.reduce
#print axioms Sibling.transfer
#print axioms two_tips
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
