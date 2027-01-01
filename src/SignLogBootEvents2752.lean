import SignLogHT3FixedBatch2752
import SignLogBootOutputs2752

/-! Actual pointer sources for every insertion. See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

inductive Creation (j : Nat) (t u : MachineState) : Prop
  | tip {a : BitVec 256} {m : Nat} : 412 ≤ j → TopHash.Saved t u a (TopHash.nonce t) 0 m → Creation j t u
  | pair {a : BitVec 256} {l r : Word} {m : Nat} : j < 412 → InList t (2*j) l → InList t (2*j+1) r →
      TopHash.Saved t u a l r m → Creation j t u

open Uniform2752.JoinLabel

/-- Actual requests and matched tags. See SignLogRetainedEvents2752.md. -/
def Paired (t : MachineState) : Prop :=
  TopSeek.label t (t.getReg .x17) = TopSeek.label t (t.getReg .x18)

inductive Made (hash : Hash) (j : Nat) (t u : MachineState) : Prop
  | tip {m : Nat} : 412 ≤ j → Fits m → TopHash.modulus t = divisor m →
      TopHash.Saved t u (hash (TopHash.packet (TopHash.tipWords t))) (TopHash.nonce t) 0 m →
      Made hash j t u
  | pair {m : Nat} : j < 412 → Fits m → TopHash.modulus t = divisor m →
      InList t (2*j) (t.getReg .x17) → InList t (2*j+1) (t.getReg .x18) → Paired t →
      TopHash.Saved t u (hash (TopHash.packet (TopHash.pairWords t)))
        (t.getReg .x17) (t.getReg .x18) m → Made hash j t u

inductive BootEvents (hash : Hash) (r : MachineState) : MachineState → Prop
  | start : BootEvents hash r r
  | read {s t : MachineState} : BootEvents hash r s → t.mem = s.mem → BootEvents hash r t
  | write {s t : MachineState} {j : Nat} {w : Word} : BootEvents hash r s → s.getReg .x4 = frame j → j < 824 →
      TopSeek.Write s t w → BootEvents hash r t
  | put {s t u v : MachineState} {j n : Nat} {b : Word} : BootEvents hash r s → s.getReg .x4 = frame j →
      2 ≤ j → j < 824 → n < cap j → listEnd s j = listStart s j + 32*n →
      Store s t u v n b → Creation j t u → Made hash j t u → BootEvents hash r v
  | tip {s t : MachineState} {j a n d : Nat} {b : Word} : BootEvents hash r s → 2 ≤ j → j < 824 →
      n ≤ cap j → TopBatch.Tip s (node j) a n d → TopBatch.FinishedTip b s t (node j) a n d →
      BootEvents hash r t
  | batch {s t : MachineState} {j : Nat} {im : Image} {b : Word} {p m : Nat} {xs : _} {cost : _} {g : HT3.Loop.Layout} : BootEvents hash r s →
      2 ≤ j → j < 412 → g.f = node j → g.kids = node (2*j) →
      g.cap = cap j → g.r ≤ cap j → HT3.Matched.Blocks im b → s.pc = TopCombine.loc b 300 →
      HT3.Loop.Input g p m s → HT3.Loop.Batch im b g p m s t xs cost →
      HT3.FixedBatch.Actual hash im b g p m s t xs cost → BootEvents hash r t

theorem BootEvents.writes {hash : Hash} {r t : MachineState} (events : BootEvents hash r t) : WalkWrites r t := by
  induction events with
  | start => exact .start
  | read _ eq ih => exact ih.read eq
  | write _ ptr hi save ih => exact ih.write ptr hi save
  | put _ ptr lo hi room count store _ _ ih => exact ih.put ptr lo hi room count store
  | tip _ lo hi _ input done ih => exact ih.tip lo hi input done
  | batch _ lo hi site _ _ _ _ _ input done _ ih => exact ih.batch lo (by omega) site input done

#print axioms BootEvents.writes
end Alias29.U2752.SignerLog.HT3Walk
