import VerifierLayerPacket
import DrawArithmetic
import EvaluatedHashStep

/-! Evaluate the draw's one HASH and read the modulus and reciprocal.
The three row loads leave the full answer available to the divider. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw (reciprocal read)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {s : MachineState} {l : Fin 4} {p : Pair}

def reply (s : MachineState) (a : BitVec 256) := writeHash (call s) a
def loadedRow (s : MachineState) (a : BitVec 256) := loadRow.res.toState (reply s a)

def scratch : List Reg := [.x5,.x6,.x10,.x11,.x12,.x13,.x14,.x26,.x27,.x30]

structure Frame (s t : MachineState) (l : Fin 4) : Prop where
  index : t.getReg .x23 = BitVec.ofNat 64 l.val
  ptr : t.getReg .x4 = row l
  leaf : t.getReg .x26 = LayerDraw.leaf s l
  tree : t.getReg .x27 = LayerDraw.tree s l
  saved : t.getMem 4400 = s.getReg .x24
  outside : ∀ a : Word, a.toNat < 4096 ∨ 4192 ≤ a.toNat → a ≠ 4400 →
    t.getMem a = s.getMem a

theorem Frame.rows {t : MachineState} (f : Frame s t l) (d : Rows s) : Rows t := by
  apply d.keep
  intro a lo _
  unfold Verifier.rows base at lo
  exact f.outside _ (by omega) (by intro eq; rw [eq] at lo; contradiction)

theorem Entry.frame (e : Entry s l p) (a : BitVec 256) : Frame s (loadedRow s a) l := by
  refine ⟨e.index,e.ptr,e.leaf_reg,e.tree_reg,rfl,?_⟩
  intro q hq neq
  change (writeHash (call s) a).getMem q = _
  simp only [writeHash, show (call s).getReg .x12 = 4160 by rfl,
    MachineState.getMem_setPC, MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hq (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hq (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hq (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hq (by decide))]
  exact outside _ _ (by omega) neq

theorem regs (s : MachineState) (a : BitVec 256) :
    RegsPreserved scratch s (loadedRow s a) := by
  have pre : RegsPreserved scratch s (reply s a) :=
    SymState.regsPreserved (st := request.res.st) (by decide) s (8280 : Word)
  have post : RegsPreserved scratch (reply s a) (loadedRow s a) :=
    SymState.regsPreserved (st := loadRow.res.st) (by decide) (reply s a) _
  exact pre.trans post (fun _ h => h) (fun _ h => h)

theorem Entry.loads (e : Entry s l p) (a : BitVec 256) :
    Steps image (reply s a) 3 3 (loadedRow s a) := by
  have ptr : (reply s a).getReg .x4 = row l := e.ptr
  have ok : loadRow.res.obligs (reply s a) := by
    simp only [Result.obligs, loadRow.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr]
    rcases cases4 l with rfl|rfl|rfl|rfl <;> decide
  exact symRun_sound loadRow (partAt 27 3 (by decide)) _ rfl ok

theorem Entry.coefficients (e : Entry s l p) (a : BitVec 256) :
    let t := loadedRow s a
    t.getReg .x30 = reciprocal l.val ∧
    DrawResidual.words (t.getReg .x13) (t.getReg .x14) = newNX l.val := by
  have d := ((e.frame a).rows e.data).constants l
  rw [← e.ptr] at d
  exact ⟨d.2.1,d.1⟩

/-- Reach the first load of the 144-bit draw at PC 8296 with the
limbs of the actual modulus in x13 and x14 and the multiplier in x30. -/
theorem Entry.receive (e : Entry s l p) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+27) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel (loadedRow s (h (query s l p))))).charge
        156 1 := by
  have q := e.atHash
  rw [show fuel+27 = fuel+3+1+23 from rfl,e.steps.execute,evalWithAnswerFn_map,
    evaluated_hash_step h _ q.op q.mode q.valid,q.input]
  have step := e.loads (h (query s l p))
  unfold reply at step
  rw [step.execute,evalWithAnswerFn_map,charge_charge,charge_charge]
  rfl

/-- Give the existing divider its post-HASH state. Changing x13, x14,
x30 and PC before writing the answer has the same result as the
three LDs afterwards, since the stores only use x12. -/
private def beforeWrite (s : MachineState) (a : BitVec 256) : MachineState :=
  { call s with regs := (loadedRow s a).regs, pc := 8292 }

theorem Entry.divide (e : Entry s l p) (a : BitVec 256) :
    let x := read a
    ∃ t, Steps image (loadedRow s a) (DrawArithmetic.instructions l x)
      (DrawArithmetic.cycles l x) t ∧ DrawArithmetic.Output (loadedRow s a) t l x := by
  obtain ⟨coeff,n⟩ := e.coefficients a
  exact DrawArithmetic.run (im := image) (s := beforeWrite s a) l a arithmetic e.atHash.valid coeff n

end Alias29.U2752.Verifier.LayerDraw
