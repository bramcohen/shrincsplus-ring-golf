import SignHT3LegacyCode2752
import HT3FirstEntry2752
import TopTwins
import TopSeekPartner
import TopSeekRows

/-! The first freshly inserted record has no earlier twin and its
sibling has no entries yet. Follow both empty scans to the parent. -/
namespace Alias29.U2752.HT3.FirstEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open TopSeek
open Frames (addr)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {s u t v w : MachineState} {a : BitVec 256} {im : Image} {b p : Word}

private theorem moveWord {x y : Word} {off : Nat}
    (keep : ∀ q : Word, q ≠ x → t.getMem q = u.getMem q)
    (ne : y + alignToDword (BitVec.ofNat 64 off) ≠ x) :
    word t y off = word u y off := by
  rw [word, word, keep _ ne]

/-- The state presented to the parent's draw code. -/
private structure Draw (u v : MachineState) : Prop where
  frame : v.getReg .x4 = addr 256
  mode : v.getReg .x7 = 0
  left : v.getReg .x9 = addr 512
  right : v.getReg .x8 = addr 513
  cursor : v.getReg .x16 = 0x4bbcb8
  step : v.getReg .x13 = 0
  side : v.getReg .x14 = 0
  flag : v.getReg .x26 = 0
  stack : v.getReg .x2 = u.getReg .x2
  last : v.getReg .x28 = addr 823
  start : word v (addr 512) 0 = 0x4bbb50
  finish : (extractWord32 (v.getMem (addr 512)) 1).toNat = 0x4bbb70
  sibling : word v (addr 513) 0 = 0x4bbcb8
  mem : ∀ q, q ≠ addr 512 → v.getMem q = u.getMem q
  retained : ∀ r ∈ persistent, v.getReg r = u.getReg r

private theorem reload (ins : CodeAt im p TopTwins.code) (seekCode : CodeAt im b code)
    (rel : p - 496 = loc b 18) (pc : u.pc = p) (h : Stored s u a) :
    ∃ v k, Steps im u k k v ∧ k ≤ 14 ∧ v.pc = loc b 24 ∧ Draw u v := by
  have layout : TopTwins.Layout u 0 := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [h.cursor,h.record,h.node] <;> decide
  obtain ⟨t,k,run,cost,out⟩ := layout.run ins pc
  have here := out.pc
  rw [TopTwins.target, h.mode, if_pos rfl, rel] at here
  have tp := (out.regs .x4 (by decide)).trans h.node
  obtain ⟨m, scan, flag, rest⟩ := out.scan
  have no : m.getReg .x26 = u.getReg .x26 ∧ ∀ q, m.getMem q = u.getMem q := by
    rcases scan with ⟨_,r,f⟩ | ⟨i,hi,_⟩
    · exact ⟨r,f⟩
    · omega
  have keep (q : Word) (ne : q ≠ addr 512) : t.getMem q = u.getMem q :=
    (rest q (by rw [h.node]; exact ne)).trans (no.2 q)
  have parent : field t 20 = addr 256 := by
    rw [field, tp, moveWord keep (by decide), h.parent]
  obtain ⟨v,next,dest,kept,frame,left,right,step,side',cursor⟩ := resume seekCode here
    (by rw [tp]; unfold Span; decide) (by rw [parent]; unfold Span; decide)
    (by rw [tp]; unfold Span; decide)
  have st : word t (field t 20) 24 = 0 := by
    rw [parent, moveWord keep (by decide), h.step]
  have sib : t.getReg .x4 ^^^ 64 = addr 513 := by rw [tp]; rfl
  have other : word t (addr 513) 0 = 0x4bbcb8 :=
    (moveWord keep (by decide)).trans h.sibling
  have same (q : Word) : v.getMem q = t.getMem q := by
    rw [MachineState.getMem, MachineState.getMem, kept.mem]
  have old := out.start
  have fin := out.newEnd
  rw [h.node] at old fin
  rw [h.record] at fin
  rw [sib, first_eq, other] at cursor
  rw [st] at step side'
  refine ⟨v,_,run.trans next,by omega,dest,frame.trans parent,?_,left.trans tp,right.trans sib,
    cursor,step,side',?_,?_,?_,?_,?_,?_,fun q ne => (same q).trans (keep q ne),?_⟩
  · exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans h.mode)
  · exact (kept.regs _ (by decide)).trans (flag.trans (no.1.trans h.flag))
  · exact (kept.regs _ (by decide)).trans (out.regs _ (by decide))
  · exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans h.snapshot.last)
  · rw [← first_eq, first, same, old]
    exact h.start
  · rw [same]; exact fin
  · rw [← first_eq, first, same]; exact other
  · intro reg hr
    simp only [persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (kept.regs _ (by decide)).trans (out.regs _ (by decide))

/-- The first scan has an empty partner range. It consumes one draw,
clears CUR and returns to seek at the parent of the first tip. -/
structure Parent (u w : MachineState) : Prop where
  frame : w.getReg .x4 = addr 256
  mode : w.getReg .x7 = 0
  flag : w.getReg .x26 = 0
  stack : w.getReg .x2 = u.getReg .x2
  last : w.getReg .x28 = addr 823
  start : word w (addr 512) 0 = 0x4bbb50
  finish : (extractWord32 (w.getMem (addr 512)) 1).toNat = 0x4bbb70
  step : word w (addr 256) 24 = 1
  cursor : word w (addr 256) 28 = 0
  keep : ∀ q, q ≠ addr 512 → q ≠ addr 256 + 24 → w.getMem q = u.getMem q
  retained : ∀ r ∈ persistent, w.getReg r = u.getReg r

private theorem empty (c : CodeAt im b code) (pc : v.pc = loc b 24) (d : Draw u v) :
    ∃ w, Steps im v 15 15 w ∧ w.pc = b ∧ Parent u w := by
  obtain ⟨x, row, start, r⟩ := TopSeek.range c pc
    (by rw [d.right]; unfold Span; decide) (by rw [d.left]; unfold Span; decide)
  have lazy : batch v = false := by rw [batch, d.mode]; rfl
  simp only [rowCost, rowPC, lazy, Bool.false_and, Bool.false_eq_true, if_false] at row start
  have ptr := r.drawPtr
  rw [current, startAt, first_eq, d.left, d.start, displacement, d.step] at ptr
  have pos : x.getReg .x20 = 0x4bbb50 := ptr
  have stop : x.getReg .x22 = 0x4bbcb8 := by
    rw [r.stop, clipped, lazy, Bool.false_and, Bool.false_and, if_neg (by decide),
      limit, startAt, first_eq, d.right, d.sibling, displacement, d.step, d.side]
    rfl
  obtain ⟨y, call, here, keep, yp, step, _, cursor, _, _, last⟩ :=
    scan c start (by rw [pos]; unfold Span; decide)
  have frame := yp.trans (r.frame.trans d.frame)
  have count := step.trans (r.step.trans d.step)
  have done : (slot y 0).ult (y.getReg .x22) = false := by
    rw [slot, cursor, r.cursor, d.cursor, last, stop]
    rfl
  obtain ⟨w, skip, dest, store, _⟩ := exhausted_range c here
    (by rw [frame]; unfold Span; decide) (n := 0) (fun i hi => by omega) done
  have mem (q : Word) (ne : q ≠ addr 256 + 24) : w.getMem q = v.getMem q := by
    rw [store.keep _ (by rw [stateAddr, frame]; exact ne), MachineState.getMem, keep.mem, r.mem]
    rfl
  have state := store.stored
  rw [stateAddr, frame, incWord, count] at state
  refine ⟨_, (row.trans call).trans skip, dest, store.frame.trans frame, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun q a e => (mem q e).trans (d.mem q a),?_⟩
  · exact (store.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((r.regs _ (by decide)).trans d.mode))
  · exact (store.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((r.regs _ (by decide)).trans d.flag))
  · exact (store.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((r.regs _ (by decide)).trans d.stack))
  · exact (store.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((r.regs _ (by decide)).trans d.last))
  · rw [word,mem _ (by decide)]; exact d.start
  · rw [mem _ (by decide)]; exact d.finish
  · change (extractWord32 (w.getMem (addr 256 + 24)) 0).zeroExtend 64 = 1
    rw [state, (WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
    rfl
  · change (extractWord32 (w.getMem (addr 256 + 24)) 1).zeroExtend 64 = 0
    rw [state, (WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl
  · intro reg hr
    have eq := d.retained reg hr
    simp only [persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (store.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
        ((r.regs _ (by decide)).trans eq))

def Back (base : Word) (s w : MachineState) (a : BitVec 256) (cost : ExecCost) : Prop :=
  w.pc = base ∧ (∃ u, Stored s u a ∧ Parent u w) ∧
    cost.steps ≤ 61178 ∧ cost.cycles ≤ 61325 ∧ cost.blocks = 1 ∧ cost.calls = 1

theorem resume (ins : CodeAt im p TopTwins.code) (seekCode : CodeAt im b code)
    (rel : p - 496 = loc b 18) (pc : u.pc = p) (h : Stored s u a) :
    ∃ w i, Steps im u i i w ∧ i ≤ 29 ∧ w.pc = b ∧ Parent u w := by
  obtain ⟨v,k,first,le,here,d⟩ := reload ins seekCode rel pc h
  obtain ⟨w,second,dest,done⟩ := empty seekCode here d
  exact ⟨w,_,first.trans second,by omega,dest,done⟩

private theorem back (ins : CodeAt im p TopTwins.code) (seekCode : CodeAt im b code)
    (rel : p - 496 = loc b 18)
    (run : SimRun im s (hQuery (TopHash.packet (words s))) 61149 (result p s)) :
    SimRun im s (hQuery (TopHash.packet (words s))) 61178 (Back b s) := by
  refine SimRun.then_steps_var (M := 29) run ?_
  rintro u a cost ⟨pc, h, steps, cycles, blocks, calls⟩ _
  obtain ⟨w,k,path,le,dest,done⟩ := resume ins seekCode rel pc h
  refine ⟨_,_,w,le,path,dest,⟨u,h,done⟩,?_,?_,?_,?_⟩ <;>
    simp only [ExecCost.add] <;> omega

theorem keygen_back (pc : s.pc = 0x1158) :
    SimRun Keygen.Image2752.image s (hQuery (TopHash.packet (words s))) 61178
      (Back 0x137c s) :=
  back TopTwins.keygen TopSeek.keygen rfl (keygen pc)

theorem signer_back (pc : s.pc = 0x5818) :
    SimRun Signer.image s (hQuery (TopHash.packet (words s))) 61178 (Back 0x5a3c s) :=
  back TopTwins.signerLegacy TopSeek.signer rfl (signer pc)

#print axioms keygen_back
#print axioms signer_back

end Alias29.U2752.HT3.FirstEntry
