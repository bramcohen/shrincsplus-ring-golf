import HonestSaltHistory
import IssuedPaths
import EvaluatedHashStep
import VerificationFixedHash
namespace Alias29.Contest.SaltWire.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open Alias29.U2752.Issued
set_option autoImplicit false
structure Port (im : Image) (t : MachineState) : Prop where
 op : fetch im t = some (.base .ECALL)
 mode : t.getReg .x5 = 0
 src : t.getReg .x10 = 4096
 bytes : t.getReg .x11 = 64
 dst : t.getReg .x12 = 4160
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
theorem Call.execute (run : Call im s t k c q) (hash : Hash) (fuel : Nat) :
  evalWithAnswerFn hash (Riscv.execute im (fuel + 1 + k) s) =
   (evalWithAnswerFn hash (Riscv.execute im fuel (writeHash t (hash q)))).charge
    (c + 130) 1 := by
 obtain ⟨prep, ⟨op, mode, valid, input⟩, one, _⟩ := run
 rw [prep.execute (fuel + 1), evalWithAnswerFn_map,
  evaluated_hash_step hash fuel op mode valid, input, one, charge_charge]
 rfl
theorem Call.answer (run : Call im s t k c q) (a : BitVec 256) (j : Nat) (hj : j < 4) :
  (writeHash t a).getMem (BitVec.ofNat 64 (4160+8*j)) = a.extractLsb' (64*j) 64 := by
 rw [writeHash, run.dst]
 obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
 all_goals rfl
#print axioms packet_call
#print axioms Call.execute
#print axioms Call.answer
end Alias29.Contest.SaltWire.Machine
