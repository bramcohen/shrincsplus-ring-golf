import SignHT3LegacyCode2752
import TopHashEntry
import TopTwins
import TopSeekPartner
import TopBatchNextFull

/-! One matched nonroot pair through the actual packet, reply,
record stores, ordered twin scan, END update and mode branch. -/
namespace Alias29.U2752.HT3.Matched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Uniform2752.JoinLabel
open TopCombine (loc)
open TopHash
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1000000

variable {im : Image} {b : Word} {s t u : MachineState} {m n : Nat} {a : BitVec 256}

structure Blocks (im : Image) (b : Word) : Prop where
  hash : CodeAt im (loc b 206) TopHash.code
  twins : CodeAt im (loc b 283) TopTwins.code
  scan : CodeAt im (loc b 141) TopSeek.code
  batch : TopBatch.BatchImage im b

theorem keygen : Blocks Keygen.Image2752.image 0x1148 :=
  ⟨TopHash.keygen,TopTwins.keygen,TopSeek.keygen,TopBatch.keygen_batch⟩

theorem signer : Blocks Signer.image 0x5808 :=
  ⟨TopHash.signerLegacy,TopTwins.signerLegacy,TopSeek.signer,TopBatch.signer_batch⟩

structure Table (s : MachineState) (n m : Nat) : Prop where
  space : Space s
  before : (s.getReg .x4).toNat + 64 ≤ (start s).toNat
  aligned : (start s).toNat % 8 = 0
  count : (start s).toNat + 32*n = (slot s).toNat
  fit : Fits m
  modEq : modulus s = divisor m

def destination (b mode : Word) :=
  if mode = 0 then loc b 159 else if mode = 1 then loc b 141 else loc b 342

theorem target (b mode : Word) : TopTwins.target (loc b 283) mode = destination b mode := by
  unfold TopTwins.target destination loc
  split_ifs <;> first
    | rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
    | rw [BitVec.add_assoc]; rfl

/-- Both words compared by the scan are exactly the fresh value.
The scan starts at the original START and stops at the original END. -/
structure Fresh (s u : MachineState) (a : BitVec 256) (n m : Nat) : Prop where
  saved : Saved s u a (s.getReg .x17) (s.getReg .x18) m
  layout : TopTwins.Layout u n
  frame : u.getReg .x4 = s.getReg .x4
  mode : u.getReg .x7 = s.getReg .x7
  cursor : u.getReg .x16 = start s
  record : u.getReg .x8 = slot s
  low : u.getReg .x13 = a.extractLsb' 0 64
  highWord : u.getReg .x15 = high a
  loMem : u.getMem (slot s) = u.getReg .x13
  hiMem : u.getMem (slot s + 8) = u.getReg .x15

theorem fresh (h : Table s n m) (saved : Saved s u a (s.getReg .x17) (s.getReg .x18) m) :
    Fresh s u a n m := by
  obtain ⟨v,data,pos,entry⟩ := saved
  have node := h.space.nodeFrame
  have f := data.regs .x4 (by decide)
  have base : start v = start s := by
    rw [start,start,f,data.mem _ (.inr node.lo)]
  have frame := (entry.kept .x4 (by decide)).trans f
  have cur := entry.scan.trans base
  have dest := entry.out.trans pos
  have lo := (entry.kept .x13 (by decide)).trans data.x13
  have hi := (entry.kept .x15 (by decide)).trans data.x15
  refine ⟨⟨v,data,pos,entry⟩,?_,frame,
    (entry.kept .x7 (by decide)).trans (data.regs _ (by decide)),cur,dest,lo,hi,?_,?_⟩
  · have := h.before
    exact ⟨⟨by rw [cur]; exact h.aligned,by rw [cur,dest]; exact h.count,
      by rw [dest]; exact h.space.dest.hi⟩,by rw [frame]; exact node.align,
      by rw [frame,cur]; omega⟩
  · rw [← pos,entry.lo,lo]
  · rw [← pos,entry.hi,hi]

def changed : List Reg := TopHash.clobber ++ [.x26]

structure Inserted (b : Word) (s t : MachineState) (a : BitVec 256) (n m : Nat) : Prop where
  pc : t.pc = destination b (s.getReg .x7)
  regs : RegsPreserved changed s t
  record : t.getReg .x8 = slot s
  startEq : start t = start s
  endEq : (slot t).toNat = (slot s).toNat + 32
  scan : ∃ u, Fresh s u a n m ∧ TopTwins.Exit u t n (loc b 283)

theorem insert (h : Table s n m) (f : Fresh s u a n m)
    (done : TopTwins.Exit u t n (loc b 283)) : Inserted b s t a n m := by
  obtain ⟨v,parsed,pos,entry⟩ := f.saved
  have regs := parsed.regs.trans entry.kept (c := TopHash.clobber) (fun _ e => e) (by decide)
  have frame := (done.regs .x4 (by decide)).trans f.frame
  have hdr : u.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
    have := h.space.nodeBefore
    rw [entry.mem _ (.inl (by rw [pos]; omega)),parsed.mem _ (.inr h.space.nodeFrame.lo)]
  refine ⟨by rw [done.pc,f.mode,target],regs.trans done.regs (by decide) (by decide),
    (done.regs .x8 (by decide)).trans f.record,?_,?_,u,f,done⟩
  · have eq := done.start
    rw [f.frame,hdr] at eq
    rw [start,start,frame,eq]
  · have eq := done.newEnd
    rw [f.frame,f.record] at eq
    rw [slot,frame,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),eq]

theorem run (c : Blocks im b) (pc : s.pc = loc b 240) (pair : PairReady s) (h : Table s n m) :
    SimRun im s (hQuery (packet (pairWords s))) (43 + (7*n+8))
      (fun t a cost => Inserted b s t a n m ∧
        ∃ k ≤ 7*n+8, cost = ⟨43+k,190+k,1,1⟩) := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  refine SimRun.then_steps_var (pair.saved c.hash here h.space h.fit h.modEq) ?_
  rintro u a _ ⟨next,saved,rfl⟩ _
  have f := fresh h saved
  have scan : u.pc = loc b 283 := by rw [next,loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨t,k,st,le,done⟩ := f.layout.run c.twins scan
  exact ⟨k,k,t,le,st,insert h f done,k,le,rfl⟩

#print axioms keygen
#print axioms signer
#print axioms fresh
#print axioms run
end Alias29.U2752.HT3.Matched
