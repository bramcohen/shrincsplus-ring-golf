import OwnerMatchedExit2752
import HT3MatchedFields2752

/-! First matching twin, readback of the fresh value and child links,
and preservation of both the request and reply. -/

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

open TopTwins (charge endWord)

structure Scanned (b : Word) (i : Nat) (s t : MachineState) (n : Nat) : Prop where
  pc : t.pc = destination b i (s.getReg .x7)
  regs : RegsPreserved [.x16,.x19,.x26] s t
  cursor : t.getReg .x16 = if s.getReg .x7 = 0 then s.getReg .x8 + 32 else s.getReg .x7 - 1
  start : extractWord32 (t.getMem (s.getReg .x4)) 0 = extractWord32 (s.getMem (s.getReg .x4)) 0
  newEnd : (extractWord32 (t.getMem (s.getReg .x4)) 1).toNat = (s.getReg .x8).toNat + 32
  scan : ∃ u, TopTwins.Outcome s u n ∧ t.getReg .x26 = u.getReg .x26 ∧
    ∀ z, z ≠ s.getReg .x4 → t.getMem z = u.getMem z

theorem scan (site : Site b i) (pc : s.pc = loc b (i+43)) (h : TopTwins.Layout s n) :
    ∃ t k, Steps Signer.image s (k+charge (s.getReg .x7)) (k+charge (s.getReg .x7)) t ∧
      k ≤ 7*n+2 ∧ Scanned b i s t n := by
  obtain ⟨u,k,loop,bound,stop,kept,out⟩ := h.toReady.scan_shared site.twins pc
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  rw [show loc b (i+43)+44 = loc b (i+54) from shift 11] at stop
  obtain ⟨t,steps,w⟩ := finish site stop frame
  rw [kept .x7 (by decide)] at steps
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨t,k,loop.trans steps,bound,by rw [w.pc,kept .x7 (by decide)],
    kept.trans w.regs (fun _ h => h) (by decide),?_,?_,?_,u,out,w.regs _ (by decide),?_⟩
  · rw [w.cursor,kept .x7 (by decide),kept .x8 (by decide)]
  · rw [word,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro z hz
    rw [w.mem,kept .x4 (by decide),if_neg hz]

open TopHash HT3.Matched
variable {a : BitVec 256}

structure Receipt (s t : MachineState) (a : BitVec 256) : Prop extends Answer t a where
  request : ∀ j < 8, t.getMem (0x2000 + BitVec.ofNat 64 (8*j)) = pairWords s j
  tree : t.getMem 0x2008 = s.getMem 0x2008

structure Inserted (b : Word) (i : Nat) (s t : MachineState) (a : BitVec 256) (n m : Nat) :
    Prop where
  pc : t.pc = destination b i (s.getReg .x7)
  regs : RegsPreserved changed s t
  cursor : t.getReg .x16 = if s.getReg .x7 = 0 then slot s + 32 else s.getReg .x7 - 1
  slotReg : t.getReg .x8 = slot s
  startEq : start t = start s
  endEq : (slot t).toNat = (slot s).toNat + 32
  record : Record s t a m
  twins : Twins s t a n
  receipt : Receipt s t a
  mem : ∀ z : Word, z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat → z ≠ s.getReg .x4 →
    (z.toNat < (slot s).toNat ∨ (slot s).toNat+32 ≤ z.toNat) →
    (∀ j < n, z ≠ old s j + 24) → t.getMem z = s.getMem z

/-- Preserve every word of the one-block packet and the four reply words.
The other writes are confined to the new record, END, and a matched twin. -/
theorem insert (h : Table s n m) (f : Fresh s u a n m) (r : Receipt s u a)
    (done : Scanned b i u t n) : Inserted b i s t a n m := by
  obtain ⟨v,parsed,pos,entry⟩ := f.saved
  have before := h.before
  have bound := h.space.dest.hi
  have lo := h.space.nodeFrame.lo
  have small : MEMORY_BYTES < 2^64 := by decide
  have count := h.count
  have regs := parsed.regs.trans entry.kept (c := TopHash.clobber) (fun _ e => e) (by decide)
  have frame := (done.regs .x4 (by decide)).trans f.frame
  have hdr : u.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
    have := h.space.nodeBefore
    rw [entry.mem _ (.inl (by rw [pos]; omega)),parsed.mem _ (.inr lo)]
  have keep (z : Word) (metaSep : z ≠ s.getReg .x4)
      (last : z.toNat < (slot s).toNat ∨ (slot s).toNat+32 ≤ z.toNat)
      (other : ∀ j < n, z ≠ old s j + 24) : t.getMem z = u.getMem z := by
    obtain ⟨y,out,_,mem⟩ := done.scan
    rw [mem _ (by rw [f.frame]; exact metaSep)]
    rcases out with ⟨_,_,same⟩|⟨j,hj,_,_,_,mark⟩
    · exact same _
    have ne : z ≠ slot s + 24 := by
      rintro rfl
      have d : (24 : Word).toNat = 24 := rfl
      rw [BitVec.toNat_add_of_lt (by omega)] at last
      omega
    rw [mark,f.record,show TopTwins.slot u j = old s j by rw [TopTwins.slot,f.cursor]; rfl,
      if_neg ne,if_neg (other j hj)]
  have low (z : Word) (hz : z.toNat < 0x2060) : t.getMem z = u.getMem z := by
    apply keep z (by rintro rfl; omega) (by omega)
    intro j hj eq
    have pos' := h.old hj
    have d : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at hz
    omega
  obtain ⟨record,twins⟩ := f.fields h done.scan
  refine ⟨by rw [done.pc,f.mode],regs.trans done.regs (by decide) (by decide),
    by rw [done.cursor,f.mode,f.record],(done.regs .x8 (by decide)).trans f.record,
    ?_,?_,record,twins,⟨⟨?_,?_⟩,?_,(low _ (by decide)).trans r.tree⟩,?_⟩
  · have eq := done.start
    rw [f.frame,hdr] at eq
    rw [start,start,frame,eq]
  · have eq := done.newEnd
    rw [f.frame,f.record] at eq
    rw [slot,frame,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),eq]
  · exact ⟨(done.regs _ (by decide)).trans r.mode,(done.regs _ (by decide)).trans r.src,
      (done.regs _ (by decide)).trans r.bytes,(done.regs _ (by decide)).trans r.dst,
      (done.regs _ (by decide)).trans r.radix⟩
  · intro j hj
    rw [low]
    · exact r.words j hj
    interval_cases j <;> decide
  · intro j hj
    rw [low]
    · exact r.request j hj
    interval_cases j <;> decide
  · intro z away node last other
    rw [keep z node last other,entry.mem _ (by rw [pos]; exact last),parsed.mem z away]

theorem Inserted.links (out : OwnerMatched.Inserted b i s t a n m) (h : Table s n m) :
    t.getWord32 (slot s+16) = (s.getReg .x17).truncate 32 ∧
    t.getWord32 (slot s+20) = (s.getReg .x18).truncate 32 := by
  have hi := h.space.dest.hi
  have al := h.space.dest.align
  have small : MEMORY_BYTES < 2^64 := by decide
  have l : (slot s+16).toNat = (slot s).toNat + 16 := by
    rw [BitVec.toNat_add_of_lt (by change (slot s).toNat+16 < 2^64; omega)]
    rfl
  have r : (slot s+20).toNat = (slot s).toNat + 20 := by
    rw [BitVec.toNat_add_of_lt (by change (slot s).toNat+20 < 2^64; omega)]
    rfl
  have ll : alignToDword (slot s+16) = slot s+16 := by
    rw [← BitVec.toNat_inj,alignToDword_toNat,l]
    omega
  have rr : alignToDword (slot s+20) = slot s+16 := by
    rw [← BitVec.toNat_inj,alignToDword_toNat,l,r]
    omega
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,ll,rr,byteOffset_eq,byteOffset_eq,l,r,
    show ((slot s).toNat+16)%8 / 4 = 0 by omega,
    show ((slot s).toNat+20)%8 / 4 = 1 by omega]
  exact ⟨out.record.left,out.record.right⟩

end Alias29.U2752.OwnerMatched
