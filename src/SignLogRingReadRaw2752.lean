import SignLogRingReadStep2752
import SignLogA5RingRange2752
import SignLogRingTwinDescend2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Verifier.Unary (Node)
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
variable {s t u v : MachineState} {h : Hash} {b n j i d : ℕ}

open LogCharge (Gathered Tags OffPacket)

def PairRead (h : Hash) (s u : MachineState) :=
  s.getMem 4112 = 0 → regs u = Unary.decode
    (h (pairQuery (s.getMem 4096) (s.getReg .x28) (regs s) (extraRegs s))) (s.getReg .x3)

theorem pairRead (h : Hash) (p : Port s) :
    PairRead h s (readPair.res.toState (answer h (pair.res.toState s))) := by
  intro pad
  have q : Port (pair.res.toState s) := ⟨p.mode,p.input,p.len,p.output⟩
  rw [readPairValue q,pairPacket p pad]
  rfl

def seedRegs (h : Hash) (v : MachineState) : Node :=
  regs (readSeed.res.toState (answer h (seed.res.toState v)))

structure SeedPort (s v : MachineState) (i j : ℕ) : Prop where
  port : Port v
  base : v.getReg .x4 = w (initial i j)
  frame : Frame s v

structure ColumnStart (h : Hash) (s t : MachineState) (i j n : ℕ) : Prop where
  off : OffPacket s t
  rad : s.getReg .x31 = 0 → t.getReg .x3 = s.getReg .x3
  seed : s.getReg .x31 ≠ 0 → t.getReg .x3 = 135
  fresh : s.getReg .x31 ≠ 0 → ∃ v, SeedPort s v i j ∧ regs t = seedRegs h v
  pair : s.getReg .x31 = 0 → ∃ v, Gathered i (enter.res.toState s) v ∧
    v.getReg .x28 = w (initial i j+256*n) ∧ PairRead h v t

structure ColumnWay (h : Hash) (d j i n : ℕ) (s t : MachineState) : Prop where
  site : Site d j i n s
  frame : Frame s t
  want : t.getReg .x29 = s.getReg .x29
  guard : t.getReg .x31 = s.getReg .x31
  radix : ColumnInput d j s → t.getReg .x3 = 131
  steps : ∃ a e, ColumnStart h s a i j n ∧ Hold s a ∧ Hold a e ∧
    t = save.res.toState e ∧
    (s.getMem 4112 = 0 → Series h a e (initial i j) n j)

inductive Line (h : Hash) (d j n : ℕ) (s : MachineState) : ℕ → MachineState → Prop
  | zero : Line h d j n s 0 s
  | succ {i : ℕ} {u t : MachineState} : Line h d j n s i u →
      ColumnWay h d j i n u t → Line h d j n s (i+1) t

structure RowWay (h : Hash) (d j : ℕ) (s t : MachineState) : Prop where
  frame : Frame s t
  turn : ∃ a e, a.mem = s.mem ∧ Tags j s a ∧ t.mem = e.mem ∧
    Line h d j (degree s j) a (width d j) e ∧ (RowInput d j s → RowResult s t j)

inductive DescentLog (h : Hash) (d : ℕ) : ℕ → MachineState → MachineState → Prop
  | done {s : MachineState} : DescentLog h d 0 s s
  | step {k : ℕ} {s u t : MachineState} : RowWay h d (k+2) s u →
      DescentLog h d k u t → DescentLog h d (k+1) s t

#print axioms pairRead
end Alias29.U2752.Signer.Scan.RingRows.Twin
