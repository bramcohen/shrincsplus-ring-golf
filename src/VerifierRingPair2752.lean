import VerifierRingPairPacket

/-! The single binary HASH and reduction on a verifier owner row.
PC 6928 is the shared entry to the subsequent unary loop. -/
namespace Alias29.U2752.Verifier.RingPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

abbrev readPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x3))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e3, r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x1b10#64), .fuel, 9, 12⟩
theorem readPair : (symRun {} (part 99 9) (pc 99) 9) = some readPair.res := by rfl

def decode (a : BitVec 256) : Label :=
  let digit := rv64_remu (a.extractLsb' 128 64) 131
  ⟨a.extractLsb' 0 64,
   ((a.extractLsb' 64 64 <<< (7 : Nat)) >>> (7 : Nat)) ||| (digit <<< (57 : Nat)),
   digit >>> (7 : Nat)⟩

def scratch := [Reg.x6,.x7,.x13,.x14,.x15,.x28,.x29]
abbrev Safe (p : Word) := p.toNat < 4096 ∨ p = 4096 ∨ p = 4112 ∨ 4192 ≤ p.toNat
def WordsAt (s : MachineState) (a : BitVec 256) :=
  ∀ j, j < 4 → s.getMem (4160 + BitVec.ofNat 64 (8*j)) = a.extractLsb' (64*j) 64

structure Reply (s t : MachineState) (i : Nat) (a : BitVec 256) : Prop where
  pc : t.pc = 6928
  ports : Ports t
  start : t.getReg .x29 = base i (row s i)
  current : t.getReg .x28 = lane i (row s i)
  value : node t = decode a
  data : PacketAt s t i
  words : WordsAt t a
  regs : RegsPreserved scratch s t
  mem : ∀ p, Safe p → t.getMem p = s.getMem p

variable {s t u : MachineState} {i : Nat} {a : BitVec 256}

private theorem write (dst : t.getReg .x12 = 4160) (a : BitVec 256) :
    WordsAt (writeHash t a) a ∧
      ∀ p : Word, p.toNat < 4160 ∨ 4192 ≤ p.toNat → (writeHash t a).getMem p = t.getMem p := by
  constructor
  · intro j hj
    rw [writeHash,dst]
    interval_cases j <;> rfl
  · intro p hp
    rw [writeHash,dst]
    simp only [MachineState.getMem_setPC,MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide))]

theorem Call.reply (c : Call s t i) (a : BitVec 256) :
    ∃ u, Steps image (writeHash t a) 9 12 u ∧ Reply s u i a := by
  let v := writeHash t a
  have pc : v.pc = 6892 := by
    change t.pc + 4 = _
    rw [c.pc]; rfl
  have dst : v.getReg .x12 = 4160 := c.ports.output
  have radix : v.getReg .x3 = 131 := c.ports.radix
  have ok : readPair.res.obligs v := by
    simp only [Result.obligs,readPair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst]
    decide
  have st := run 99 9 readPair (by decide) v pc ok
  obtain ⟨words,frame⟩ := write c.ports.output a
  let u := readPair.res.toState v
  have lo : v.getMem (v.getReg .x12) = a.extractLsb' 0 64 := by
    rw [dst]; exact words 0 (by decide)
  have mid : v.getMem (v.getReg .x12 + 8#64) = a.extractLsb' 64 64 := by
    rw [dst]; exact words 1 (by decide)
  have hi : v.getMem (v.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
    rw [dst]; exact words 2 (by decide)
  have value : node u = decode a := by
    simp only [node,u,Result.toState_getReg,readPair.res,RegFile.get,E.eval,BinOp.eval,
      lo,mid,hi,radix]
    rfl
  have keep : RegsPreserved scratch t u := SymState.regsPreserved rfl v _
  refine ⟨u,st,rfl,⟨radix,c.ports.mode,c.ports.input,c.ports.len,dst,
    (frame 4112 (by decide)).trans c.ports.pad⟩,c.start,c.current,value,?_,words,
    c.regs.trans keep (by simp [temp,scratch]) (fun _ h => h),?_⟩
  · intro j hj
    have low : (4096#64 + BitVec.ofNat 64 (8*j)).toNat < 4160 := by
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    exact (frame _ (.inl low)).trans (c.data j hj)
  · intro p hp
    have outside : Outside p := hp.imp_right (fun h =>
      h.imp_right (fun h => h.imp_right (fun high => by omega)))
    have off : p.toNat < 4160 ∨ 4192 ≤ p.toNat := by
      rcases hp with h|rfl|rfl|h <;> first | decide | omega
    exact (frame p off).trans (c.mem p outside)

/-- Obtain the plain, unmodified serial and row pointer facts used at
the next unary entry. The cap condition is separate from this block. -/
theorem Reply.ready (r : Reply s t i a) (f : Entry s i) (pos : 0 < cap (row s i)) :
    t.pc = (if 0 < cap (row s i) then 6928 else 7040) ∧
    t.getReg .x28 = base i (row s i) + BitVec.ofNat 64 (256 * cap (row s i)) ∧
    t.getReg .x8 = Forward.slot i ∧ t.getReg .x9 = BitVec.ofNat 64 i ∧
    t.getMem (Forward.slot i) = row s i := by
  have small := f.bound
  exact ⟨r.pc.trans (if_pos pos).symm,r.current,
    (r.regs _ (by decide)).trans f.addr,(r.regs _ (by decide)).trans f.index,
    r.mem _ (.inr (.inr (.inr (by rw [Forward.slot_nat (by omega)]; omega))))⟩

private theorem floor (col : BitVec 16) :
    45*2^26 ≤ ((45#64 <<< (26 : Nat)) +
      (col.zeroExtend 64 <<< (14 : Nat)) + 256#64 + 8704#64).toNat := by
  have := col.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.zeroExtend,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

/-- The guard's live x24 is above the largest owner serial in an
ordinary row. No restriction on the cap byte is needed for this. -/
theorem Reply.below (r : Reply s t i a) (f : Entry s i)
    (col : (column (row s i)).toNat < 2049)
    {source : MachineState} (limit : s.getReg .x24 = Forward.serial source + 8704) :
    (t.getReg .x29).toNat + 256 * cap (row s i) < (t.getReg .x24).toNat := by
  have lower : 45*2^26 ≤ (t.getReg .x24).toNat := by
    rw [r.regs _ (by decide),limit]
    exact floor (extractHalfword (Forward.item source 45) 0)
  apply Nat.lt_of_lt_of_le _ lower
  rw [r.start,base_nat f.bound,cap]
  have := (extractByte (row s i) 5).isLt
  have := f.bound
  omega

structure Done (h : Hash) (s t : MachineState) (i : Nat) : Prop
    extends Reply s t i (h (request s i)) where
  segment : FixedSegment image h (Eq t) s 1 (44+extra i)
  execute : ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+(42+extra i)) s) =
    (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (174+extra i) 1

theorem Entry.execute (f : Entry s i) (h : Hash) : ∃ u, Done h s u i := by
  obtain ⟨t,p,c⟩ := f.prepare
  obtain ⟨u,q,r⟩ := c.reply (h (request s i))
  have tail : FixedSegment image h (Eq u) t 1 12 := by
    have one : (hashInput t).blocks = 1 := by rw [c.query]; rfl
    rw [← one,← Nat.add_zero (hashInput t).blocks]
    refine .hash c.op c.ports.mode c.valid ?_
    rw [c.query]
    exact .steps q (.next rfl)
  refine ⟨u,r,?_,fun fuel => ?_⟩
  · rw [show 44+extra i = 32+extra i+12 by omega]
    exact .steps p tail
  · rw [show fuel+(42+extra i) = fuel+9+1+(32+extra i) by omega,
      p.execute,evalWithAnswerFn_map,evaluated_hash_step h (fuel+9) c.op c.ports.mode c.valid,
      c.query,q.execute,evalWithAnswerFn_map,Execution.charge_charge,Execution.charge_charge]
    rw [show 174+extra i = 32+extra i+(130+12) by omega]
    rfl

#print axioms Call.reply
#print axioms Reply.ready
#print axioms Reply.below
#print axioms Entry.execute
end Alias29.U2752.Verifier.RingPair
