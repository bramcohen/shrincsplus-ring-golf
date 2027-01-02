import SignOwnerPrefixDraw

/-! The first completed child length bounds the draw, and the second
clips the exclusive end of the partner range. A cursor carried from
the lazy pass may already be past that clipped end. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open TopBatch (w read small)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {h : Tree} {i : Nat} {p : Word}

theorem Prepared.disp (d : Prepared s i) :
    (displacement s).toNat = (i/2)*32 := by
  have := d.room
  rw [displacement,d.step,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    small (by omega),Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

theorem Prepared.current_span (d : Prepared s i) (test : long s = false) :
    TopHash.Span (current s) 32 := by
  have := d.room
  have ⟨lo,hi,al⟩ : Point (startAt s .x9) := d.source.start
  have up : (complete s .x9).toNat + 32 ≤ 2^24 := d.source.reserve
  rw [← show startAt s .x9 = TopSeek.first s (s.getReg .x9) from rfl] at lo hi al
  have disp := d.disp
  have eq : (current s).toNat = (startAt s .x9).toNat + (i/2)*32 := by
    rw [current,BitVec.toNat_add_of_lt (by omega),disp]
  simp only [long,BitVec.ult,Bool.not_eq_false',decide_eq_true_eq] at test
  constructor <;> try unfold MEMORY_BYTES
  all_goals omega

theorem Prepared.stop (d : Prepared s i) (mode : TopSeek.batch s = true)
    (test : long s = false) : Point (clipped s) ∧ (clipped s).toNat + 32 ≤ 2^24 := by
  rw [clipped,mode,test]
  by_cases inside : within s = true
  · rw [inside]
    change Point (TopSeek.limit s) ∧ (TopSeek.limit s).toNat + 32 ≤ 2^24
    have := d.room
    have ⟨lo,hi,al⟩ : Point (startAt s .x8) := d.partner.start
    have high : (complete s .x8).toNat + 32 ≤ 2^24 := d.partner.reserve
    simp only [within,BitVec.ult,decide_eq_true_eq] at inside
    have bit0 : (s.getReg .x14 <<< (5:Nat)).toNat = 0 ∨
        (s.getReg .x14 <<< (5:Nat)).toNat = 32 := by
      rcases d.bit with e|e <;> rw [e] <;> decide
    rw [← show startAt s .x8 = TopSeek.first s (s.getReg .x8) from rfl] at lo hi al
    have disp := d.disp
    have pos : (startAt s .x8 + displacement s).toNat =
        (startAt s .x8).toNat + (i/2)*32 := by
      rw [BitVec.toNat_add_of_lt (by omega),disp]
    have eq : (TopSeek.limit s).toNat =
        (startAt s .x8).toNat+(i/2)*32+(s.getReg .x14 <<< (5:Nat)).toNat := by
      rw [TopSeek.limit,BitVec.toNat_add_of_lt (by omega),pos]
    exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
  · rw [Bool.eq_false_iff.mpr inside]
    exact ⟨d.partner.stop,d.partner.reserve⟩

/-- A saved STEP or CUR is the only write performed between seek
and either advance or matched. -/
structure Change (s t : MachineState) : Prop where
  regs : RegsPreserved TopSeek.scratch s t
  frame : t.getReg .x4 = s.getReg .x4
  mem : ∀ x, x ≠ node+24 → t.getMem x = s.getMem x

theorem Change.prepend (c : Change t u) (k : Kept s t) (ptr : t.getReg .x4 = s.getReg .x4) :
    Change s u :=
  ⟨k.regs.trans c.regs (fun _ e => e) (fun _ e => e),c.frame.trans ptr,
    fun x ne => (c.mem x ne).trans (congrFun k.mem x)⟩

theorem changed {v : Word} (ptr : s.getReg .x4 = node) (write : Write s t v) :
    Change s t := by
  refine ⟨write.regs,write.frame,?_⟩
  intro x ne
  exact write.keep _ (by rw [stateAddr,ptr]; exact ne)

inductive Decision (h : Tree) (i : Nat) (t : MachineState) : Prop where
  | advance (pc : t.pc = h.seek) (step : field t 24 = w (i+1)) (zero : field t 28 = 0)
  | pair (pc : t.pc = loc h.seek 90) (step : field t 24 = w i) (cursor : Point (field t 28))
      (left : TopHash.Span (t.getReg .x17) 16) (right : TopHash.Span (t.getReg .x18) 16)

private theorem halfStep (ptr : s.getReg .x4 = node) :
    field s 24 = (extractWord32 (s.getMem (node+24)) 0).zeroExtend 64 ∧
    field s 28 = (extractWord32 (s.getMem (node+24)) 1).zeroExtend 64 := by
  unfold field
  rw [ptr]
  exact ⟨rfl,rfl⟩

private theorem truncate (p : Word) (small : p.toNat < 2^32) :
    (p.truncate 32).zeroExtend 64 = p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt small]

theorem advanced (ptr : s.getReg .x4 = node) (step : s.getReg .x13 = w i)
    (bound : i < 2^21) (write : Write s t (incWord s)) (pc : t.pc = h.seek) :
    Decision h i t := by
  have ⟨lo,hi⟩ := halfStep (write.frame.trans ptr)
  have e := write.stored
  rw [incWord,step,stateAddr,ptr,show w i + 1 = w (i+1) from bv_ofNat_add _ _] at e
  rw [e,(WordMem.extractWord32_replaceWord32_other _ _).2,
    (WordMem.extractWord32_replaceWord32_same _ _).1,
    truncate _ (by rw [small (by omega)]; omega)] at lo
  rw [e,(WordMem.extractWord32_replaceWord32_same _ _).2] at hi
  exact .advance pc lo hi

theorem paired {q : Word} (ptr : s.getReg .x4 = node) (step : field s 24 = w i)
    (write : Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 (q.truncate 32)))
    (pc : t.pc = loc h.seek 90) (next : Point q)
    (left : TopHash.Span (t.getReg .x17) 16) (right : TopHash.Span (t.getReg .x18) 16) :
    Decision h i t := by
  have ⟨lo,hi⟩ := halfStep (write.frame.trans ptr)
  have e := write.stored
  rw [stateAddr,ptr] at e
  rw [e,(WordMem.extractWord32_replaceWord32_other _ _).2,← (halfStep ptr).1] at lo
  rw [e,(WordMem.extractWord32_replaceWord32_same _ _).2,truncate _ (by have := next.hi; omega)] at hi
  exact .pair pc (lo.trans step) (hi.symm ▸ next) left right

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
