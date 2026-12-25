import HonestSaltHistory
import IssuedPaths
import EvaluatedHashStep
import VerificationFixedHash

/-! Sections 3.2 and 3.7. Relate a signer's one-block seed and scan calls
to the queries of `HonestSaltWire`. Only the preparatory steps, fetch,
registers and buffer words depend on the image. -/

namespace Alias29.Contest.SaltWire.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open Alias29.U2752.Issued
set_option autoImplicit false

/-- The HASH arguments in the inherited signing layout. -/
structure Port (im : Image) (t : MachineState) : Prop where
  op : fetch im t = some (.base .ECALL)
  mode : t.getReg .x5 = 0
  src : t.getReg .x10 = 4096
  bytes : t.getReg .x11 = 64
  dst : t.getReg .x12 = 4160

/-- The entry state can be the actual state from the sign loader. The
message comes from bytes 48 through 79. The last word is padding. -/
structure Header (entry t : MachineState) (tag : Word) : Prop where
  first : t.getMem 4096 = tag
  m0 : t.getMem 4120 = entry.getMem 48
  m1 : t.getMem 4128 = entry.getMem 56
  m2 : t.getMem 4136 = entry.getMem 64
  m3 : t.getMem 4144 = entry.getMem 72
  pad : t.getMem 4152 = 0

structure Packet (entry t : MachineState) (tag lo hi : Word) : Prop extends Header entry t tag where
  low : t.getMem 4104 = lo
  high : t.getMem 4112 = hi

/-- Registers used to assemble the next salt, before any stores. -/
structure Counter (s : MachineState) (a : BitVec 256) (i : Nat) : Prop where
  lo : s.getReg .x8 = a.extractLsb' 0 64
  hi : s.getReg .x9 = (a.extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  ix : s.getReg .x18 = BitVec.ofNat 64 i

def low (s : MachineState) : Word := s.getReg .x8 + s.getReg .x18

def high (s : MachineState) : Word :=
  let carry : Word := if (low s).ult (s.getReg .x8) then 1 else 0
  ((s.getReg .x9 + carry) <<< (36 : Nat)) >>> (36 : Nat)

/-- An ordinary prefix ending at a checked, single-block HASH instruction. -/
structure Call (im : Image) (s t : MachineState) (k c : Nat) (q : Query) : Prop where
  prep : Steps im s k c t
  atHash : QueryAt im q t
  one : q.blocks = 1
  dst : t.getReg .x12 = 4160

variable {im : Image} {entry s t : MachineState} {k c i : Nat} {q : Query}
  {tag lo hi : Word} {h : Hash}

theorem packet_call (run : Steps im s k c t) (args : Port im t)
    (data : Packet entry t tag lo hi) : Call im s t k c (block entry tag lo hi) := by
  have valid := hashArgumentsValid_of t 4096 4160 1 args.src args.bytes args.dst (by decide)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨run, ⟨args.op, args.mode, valid, ?_⟩, rfl, args.dst⟩
  refine hashInput_eq_mkQuery t 4096 1 (by decide) _ args.src args.bytes (by decide) (by decide) ?_
  intro j hj
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  · exact data.first
  · exact data.low
  · exact data.high
  · exact data.m0
  · exact data.m1
  · exact data.m2
  · exact data.m3
  · exact data.pad

theorem seed_call (run : Steps im s k c t) (args : Port im t)
    (data : Packet entry t 2 (entry.getMem 0) (entry.getMem 8)) :
    Call im s t k c (seed entry) := packet_call run args data

theorem scan_call (run : Steps im s k c t) (args : Port im t)
    (counter : Counter s (h (seed entry)) i)
    (data : Packet entry t 3 (low s) (high s)) :
    Call im s t k c (index entry h i) := by
  have eq : block entry 3 (low s) (high s) = index entry h i := by
    unfold high low
    rw [counter.lo, counter.hi, counter.ix]
    rfl
  rw [← eq]
  exact packet_call run args data

/-- The physical index first wraps at 64 bits. Addition of the seed
and that index wraps at 92 bits, including a carry out of the low word. -/
theorem Call.salt (run : Call im s t k c (index entry h i)) :
    hashInput t = message entry (start (h (seed entry)) + ((i % 2^64 : Nat) : Salt)) := by
  rw [run.atHash.input, index, stream_eq, BitVec.toNat_ofNat]

/-- Full cost, including exactly one call to the oracle. -/
theorem Call.sim (run : Call im s t k c q) :
    SimRun im s (hQuery q) (k+1)
      (fun u a cost => u = writeHash t a ∧ cost = ⟨k+1, c+130, 1, 1⟩) := by
  obtain ⟨prep, ⟨op, mode, valid, input⟩, one, _⟩ := run
  refine (SimRun.steps_then prep (SimRun.of_hash op mode valid input)).conseq le_rfl ?_
  rintro u a cost ⟨_, ⟨rfl,rfl⟩, _, rfl⟩ _
  exact ⟨rfl, by rw [one]; rfl⟩

/-- With any remaining fuel, the interpreter charges the same exact
cost and continues from the state containing this particular answer. -/
theorem Call.execute (run : Call im s t k c q) (hash : Hash) (fuel : Nat) :
    evalWithAnswerFn hash (Riscv.execute im (fuel + 1 + k) s) =
      (evalWithAnswerFn hash (Riscv.execute im fuel (writeHash t (hash q)))).charge
        (c + 130) 1 := by
  obtain ⟨prep, ⟨op, mode, valid, input⟩, one, _⟩ := run
  rw [prep.execute (fuel + 1), evalWithAnswerFn_map,
    evaluated_hash_step hash fuel op mode valid, input, one, charge_charge]
  rfl

/-- The fixed-hash cost interface charges ordinary cycles separately. -/
theorem Call.fixed (run : Call im s t k c q) (hash : Hash) :
    FixedSegment im hash (Eq (writeHash t (hash q))) s 1 c := by
  obtain ⟨prep, ⟨op, mode, valid, input⟩, one, _⟩ := run
  have tail : FixedSegment im hash (Eq (writeHash t (hash q))) t
      ((hashInput t).blocks + 0) 0 :=
    .hash op mode valid (by rw [input]; exact .next rfl)
  rw [input, one] at tail
  exact .steps prep tail

/-- The answer is split into four little-endian words at 4160. -/
theorem Call.answer (run : Call im s t k c q) (a : BitVec 256) (j : Nat) (hj : j < 4) :
    (writeHash t a).getMem (BitVec.ofNat 64 (4160+8*j)) = a.extractLsb' (64*j) 64 := by
  rw [writeHash, run.dst]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals rfl

/-- The answer overwrites none of the reusable message words or padding. -/
theorem Call.header (run : Call im s t k c q) (header : Header entry t tag)
    (a : BitVec 256) : Header entry (writeHash t a) tag := by
  rw [writeHash, run.dst]
  exact ⟨header.first, header.m0, header.m1, header.m2, header.m3, header.pad⟩

#print axioms packet_call
#print axioms seed_call
#print axioms scan_call
#print axioms Call.salt
#print axioms Call.sim
#print axioms Call.execute
#print axioms Call.fixed
#print axioms Call.answer
#print axioms Call.header
end Alias29.Contest.SaltWire.Machine
