import SignRingHash2752
import Alias29PkCalls

/-! First three lanes of each fixed-hash reply and the live registers
after the three different readers. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Pk (writeHash_getMem_words)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure Reply (s t : MachineState) : Prop where
  left : s.getReg .x12 = 4160
  right : t.getReg .x12 = 4160
  low : t.getMem 4160#64 = s.getMem 4160#64
  mid : t.getMem 4168#64 = s.getMem 4168#64
  high : t.getMem 4176#64 = s.getMem 4176#64

structure Value (s t : MachineState) : Prop where
  low : t.getReg .x13 = s.getReg .x13
  mid : t.getReg .x14 = s.getReg .x14
  high : t.getReg .x15 = s.getReg .x15
  radix : t.getReg .x3 = s.getReg .x3

variable {s t : MachineState}

theorem reply (h : Hash) (l : Port s) (r : Port t) (eq : hashInput t = hashInput s) :
    Reply (answer h s) (answer h t) := by
  have a := writeHash_getMem_words s (h (hashInput s))
  have b := writeHash_getMem_words t (h (hashInput t))
  rw [l.output] at a
  rw [r.output,eq] at b
  unfold answer
  rw [eq]
  exact ⟨l.output,r.output,b.1.trans a.1.symm,b.2.1.trans a.2.1.symm,b.2.2.1.trans a.2.2.1.symm⟩

theorem Reply.seed_value (e : Reply s t) :
    Value (readSeed.res.toState s) (readSeed.res.toState t) := by
  constructor <;> simp [Result.toState_getReg,readSeed.res,RegFile.get,E.eval,BinOp.eval,
    e.left,e.right,e.low,e.mid]

theorem Reply.pair_value (e : Reply s t) (rad : t.getReg .x3 = s.getReg .x3) :
    Value (readPair.res.toState s) (readPair.res.toState t) := by
  constructor <;> simp [Result.toState_getReg,readPair.res,RegFile.get,E.eval,BinOp.eval,
    e.left,e.right,e.low,e.mid,e.high,rad]

theorem Reply.link_value (e : Reply s t) (rad : t.getReg .x3 = s.getReg .x3) :
    Value (readLink.res.toState s) (readLink.res.toState t) := by
  constructor <;> simp [Result.toState_getReg,readLink.res,RegFile.get,E.eval,BinOp.eval,
    e.left,e.right,e.low,e.mid,e.high,rad]

#print axioms reply
#print axioms Reply.seed_value
#print axioms Reply.pair_value
#print axioms Reply.link_value
end Alias29.U2752.Signer.Scan.RingRows.Twin
