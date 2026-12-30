import SignLogRetainedWalk2752
import HT3LoopTree2752

/-! See SignLogRetainedBatchSlots2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Alias29.U2752.HT3
open Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256} {hash : Hash}

structure SlotEq (s t : MachineState) (x : Word) : Prop where
  lo : t.getMem x = s.getMem x
  hi : t.getMem (x+8) = s.getMem (x+8)
  links : t.getMem (x+16) = s.getMem (x+16)
  tag : extractWord32 (t.getMem (x+24)) 0 = extractWord32 (s.getMem (x+24)) 0

theorem SlotEq.trans {x : Word} (ab : SlotEq s t x) (bc : SlotEq t u x) : SlotEq s u x :=
  ⟨bc.lo.trans ab.lo,bc.hi.trans ab.hi,bc.links.trans ab.links,bc.tag.trans ab.tag⟩

theorem SlotEq.record (eq : SlotEq t u (slot s)) (rec : Matched.Record s t a m) :
    Matched.Record s u a m :=
  ⟨eq.lo.trans rec.lo,eq.hi.trans rec.hi,by rw [eq.links,rec.left],
    by rw [eq.links,rec.right],by rw [eq.tag,rec.label]⟩

theorem lowTwin (exit : TopTwins.Exit u v n b) (x : Word) (ne : x ≠ u.getReg .x4) :
    extractWord32 (v.getMem x) 0 = extractWord32 (u.getMem x) 0 := by
  obtain ⟨z,out,_,keep⟩ := exit.scan
  rw [keep _ ne]
  rcases out with ⟨_,_,same⟩ | ⟨r,_,_,_,_,mark⟩
  · rw [same]
  rw [mark]
  split
  · rename_i e
    rw [e]
    exact (TopTwins.flag_halves _).1
  split
  · rename_i e
    rw [e]
    exact (TopTwins.flag_halves _).1
  rfl

theorem oldTag (h : Matched.Table s n m) (out : Matched.Appended b s t a n m)
    (apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat) (lt : k < n) :
    extractWord32 (t.getMem (Matched.old s k+24)) 0 =
      extractWord32 (s.getMem (Matched.old s k+24)) 0 := by
  obtain ⟨u,ins,_,saved⟩ := out.prior
  have count := h.count
  have hi := h.space.dest.hi
  have before := h.before
  have lo := h.space.nodeFrame.lo
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  have off : (24 : Word).toNat = 24 := rfl
  let q := Matched.old s k+24
  have addr : q.toNat = (start s).toNat+32*k+24 := by
    unfold q
    rw [BitVec.toNat_add_of_lt (by omega),atOld,off]
  have field : q ≠ alignToDword (u.getReg .x4+52) := by
    intro eq
    rw [eq,alignToDword_toNat,ins.regs .x4 (by decide),
      BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 52 < 2^64; omega),
      show (52 : Word).toNat = 52 from rfl] at addr
    omega
  have arr : q ≠ alignToDword (TopCombine.used u) := by
    intro eq
    rw [eq,alignToDword_toNat,(ins.cursors h).1] at addr
    omega
  have same : t.getMem q = (TopCombine.inserted u (slot s)).getMem q := congrFun saved.mem q
  rw [TopCombine.inserted,WordMem.setWord32_eq,MachineState.getMem_setMem_ne field,
    WordMem.setWord32_eq,MachineState.getMem_setMem_ne arr] at same
  obtain ⟨v,f,done⟩ := ins.scan
  obtain ⟨r,data,pos,e⟩ := f.saved
  have ne : q ≠ v.getReg .x4 := by
    rw [f.frame]
    exact ne_of_apply_ne BitVec.toNat (by omega)
  change extractWord32 (t.getMem q) 0 = extractWord32 (s.getMem q) 0
  rw [same,lowTwin done q ne,e.mem _ (by rw [pos]; omega),data.mem _ (.inr (by omega))]

theorem slotBefore (live : Live g p m n s xs i j) (h : Bounds g p m) :
    (slot s).toNat+32 ≤ (TopCombine.used s).toNat := by
  obtain ⟨_,pos,sep⟩ := live.table h
  have := g.array.2
  have := live.cur.valid.2
  rw [pos,live.cur.ready.position,small (by omega),small (by omega)]
  unfold TopBatch.Next.Layout.pos
  omega

theorem oldSlot (live : Live g p m n s xs i j) (h : Bounds g p m)
    (out : Matched.Appended b s t a n m) (lt : k < n) :
    SlotEq s t (w (g.a+32*k)) := by
  have prior := (appendedWords live h out).1 k lt
  have lo := prior 0 (by decide)
  rw [BitVec.add_zero] at lo
  refine ⟨lo,prior 8 (by decide),prior 16 (by decide),?_⟩
  have first : start s = w g.a := by
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    rw [startRead s _ h.aligned.1 (by omega) live.cur.ready.ctl.frame,
      live.cur.ready.data.start]
  have addr : w (g.a+32*k) = Matched.old s k := by
    rw [Matched.old,first,bv_ofNat_add]
  rw [addr]
  exact oldTag (live.table h).1 out (slotBefore live h) lt

#print axioms SlotEq.trans
#print axioms SlotEq.record
#print axioms lowTwin
#print axioms oldTag
#print axioms slotBefore
#print axioms oldSlot
end Alias29.U2752.SignerLog.HT3Walk
end
