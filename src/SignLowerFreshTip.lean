import SignLowerTipIndex
import TopHashPacket
import LowerLeafExport

/-! The installed fields at an arbitrary lower tip suffice to
recover the ready HASH ports, nonce, header and triple address. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 700000

variable {s t u : MachineState} {l : Layer} {j i : Nat}

structure FreshTip (l : Layer) (t : MachineState) (j i : Nat) : Prop where
  pc : t.pc = tipPC l
  node : t.getReg .x4 = addr j
  index : i = leafIndex l j
  bound : i < LowerLeaf.count l
  header : TopHash.header t = tipTag l i
  triple : TopHash.triple t = LeafMark.triples i
  nonce : TopHash.nonce t = 0
  ready : TopHash.TipReady t

private theorem pointer (hi : i < 992) :
    ((72 * w i + 0x80000).truncate 32).zeroExtend 64 = LeafMark.triples i := by
  apply BitVec.eq_of_toNat_eq
  rw [LowerLeaf.triples_nat hi.le,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
    BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_mul,
    show (72 : Word).toNat = 72 from rfl,show (0x80000 : Word).toNat = 0x80000 from rfl,
    bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (show 72*i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 72*i + 0x80000 < 2^64 by omega),
    Nat.mod_eq_of_lt (show 72*i + 0x80000 < 2^32 by omega),
    Nat.mod_eq_of_lt (show 72*i + 0x80000 < 2^64 by omega),Nat.add_comm]

theorem FreshTip.installed (ready : Ready l u s) (lo : count l / 2 ≤ j) (hi : j < count l)
    (pc : t.pc = tipPC l) (ptr : t.getReg .x4 = addr j) (ports : TopHash.Ports t)
    (same : ∀ off ∈ [0,32,40], t.getMem (addr j + off) = s.getMem (addr j + off)) :
    FreshTip l t j (leafIndex l j) := by
  have first : 1 ≤ count l / 2 := by cases l <;> decide
  have frame := ready.read j (by omega) hi
  have span := frame_span hi
  have size : count l / 2 = LowerLeaf.count l := by cases l <;> rfl
  have bound : leafIndex l j < LowerLeaf.count l := lt_of_lt_of_le (leafIndex_lt lo hi) size.le
  have max : LowerLeaf.count l ≤ 992 := by cases l <;> decide
  have idx := leaf_index lo hi
  have triple : TopHash.triple t = LeafMark.triples (leafIndex l j) := by
    rw [TopHash.triple,ptr,same _ (by decide)]
    refine (TopSeek.word_eq_getWord32 span.1 s 40).trans ?_
    have link := frame.triple lo
    rw [idx] at link
    exact (congrArg (BitVec.zeroExtend 64) link).trans (pointer (bound.trans_le max))
  refine ⟨pc,ptr,rfl,bound,?_,triple,?_,ports,?_,?_⟩
  · rw [TopHash.header,ptr,same _ (by decide),frame.header,LowerFrames.header,if_neg (by omega),idx]
    rfl
  · have empty : TopSeek.word s (addr j) 4 = TopSeek.word s (addr j) 0 := by
      rw [TopSeek.word_eq_getWord32 span.1,TopSeek.word_eq_getWord32 span.1]
      exact (congrArg (BitVec.zeroExtend 64) frame.finish).trans
        (congrArg (BitVec.zeroExtend 64) frame.start).symm
    simp only [TopSeek.word,show alignToDword (w 4) = 0#64 from rfl,
      show alignToDword (w 0) = 0#64 from rfl,BitVec.add_zero] at empty
    change (extractWord32 (s.getMem (addr j)) 1).zeroExtend 64 =
      (extractWord32 (s.getMem (addr j)) 0).zeroExtend 64 at empty
    have eq : t.getMem (addr j) = s.getMem (addr j) := by simpa using same 0 (by decide)
    rw [TopHash.nonce,ptr,eq]
    change ((extractWord32 (s.getMem (addr j)) 1).zeroExtend 64 -
      (extractWord32 (s.getMem (addr j)) 0).zeroExtend 64) >>> (5 : Nat) = 0
    rw [empty,BitVec.sub_self]
    rfl
  · rw [ptr]
    refine ⟨?_,span.2,span.1⟩
    rw [addr_nat (hi.trans_le (count_le l)).le,base]
    omega
  · rw [triple]
    have n := LowerLeaf.triples_nat (bound.le.trans max)
    constructor <;> rw [n] <;> (try unfold MEMORY_BYTES) <;> omega

theorem Ready.idle (ready : Ready l u s) (lo : 1 ≤ j) (hi : j < LowerFrames.count l)
    (same : t.getMem (addr j + 24) = s.getMem (addr j + 24)) :
    TopSeek.word t (addr j) 24 = 0 ∧ TopSeek.word t (addr j) 28 = 0 := by
  have old := ready.read j lo hi
  have rd := TopSeek.word_eq_getWord32 (frame_span hi).1 s
  have first := (rd 24).trans (congrArg (BitVec.zeroExtend 64) old.step)
  have second := (rd 28).trans (congrArg (BitVec.zeroExtend 64) old.cur)
  constructor
  · rw [TopSeek.word,show alignToDword (w 24) = 24 from rfl,same]; exact first
  · rw [TopSeek.word,show alignToDword (w 28) = 24 from rfl,same]; exact second

/-- The path and its final frame reads are checked in the same state.
In particular no additional facts about an intermediate state are needed. -/
theorem Descent.fresh {p : Word} {d : Nat} (path : Descent t p d (addr j))
    (pc : t.pc = seekPC l) (ptr : t.getReg .x4 = p) (idle : t.getReg .x7 = 0)
    (ports : TopHash.Ports t) (ready : Ready l u s) (lo : count l / 2 ≤ j) (hi : j < count l)
    (same : ∀ off ∈ [0,32,40], t.getMem (addr j + off) = s.getMem (addr j + off)) :
    ∃ v, Steps Signer.image t (18*d + 6) (18*d + 6) v ∧ TopSeek.Kept t v ∧
      FreshTip l v j (leafIndex l j) := by
  obtain ⟨v,run,here,node,keep⟩ := path.run pc ptr idle
  refine ⟨v,run,keep,FreshTip.installed ready lo hi here node ?_ ?_⟩
  · exact ⟨(keep.regs _ (by decide)).trans ports.mode,(keep.regs _ (by decide)).trans ports.src,
      (keep.regs _ (by decide)).trans ports.bytes,(keep.regs _ (by decide)).trans ports.dst,
      (keep.regs _ (by decide)).trans ports.radix⟩
  · intro off ho
    exact (congrFun keep.mem _).trans (same off ho)

#print axioms FreshTip.installed
#print axioms Ready.idle
#print axioms Descent.fresh
end Alias29.U2752.LowerFrames
