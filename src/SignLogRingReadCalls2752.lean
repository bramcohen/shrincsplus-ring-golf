import SignLogRingTwinCalls2752
import VerifierRingWalk2752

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

open Alias29.Images.Pk (writeHash_getMem_words)

def regs (s : MachineState) : Node :=
  ⟨s.getReg .x13,s.getReg .x14,s.getReg .x15⟩

def extraRegs (s : MachineState) : Node :=
  ⟨s.getReg .x16,s.getReg .x17,s.getReg .x18⟩

theorem Value.regs_eq (eq : Value s t) : regs t = regs s := by
  rw [regs,regs,eq.low,eq.mid,eq.high]

def pairQuery (hd tag : Word) (l r : Node) :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl
    (RingPair.words hd tag (RingWalk.limb l) (RingWalk.limb r))

theorem linkPacket (p : Port s) (pad : s.getMem 4112 = 0) :
    hashInput (link.res.toState s) =
      Unary.query (s.getMem 4096) (s.getReg .x28 - 256) (regs s) := by
  have q : Port (link.res.toState s) := ⟨p.mode,p.input,p.len,p.output⟩
  apply hashInput_eq_mkQuery _ 4096 1 le_rfl _ q.input q.len (by decide) (by decide)
  intro i hi
  interval_cases i <;> simp [w,Result.toState_getMem,link.res,memEval,Addr.eval,E.eval,
    BinOp.eval,p.input,pad,Unary.words,regs,BitVec.sub_eq_add_neg]

theorem pairPacket (p : Port s) (pad : s.getMem 4112 = 0) :
    hashInput (pair.res.toState s) =
      pairQuery (s.getMem 4096) (s.getReg .x28) (regs s) (extraRegs s) := by
  have q : Port (pair.res.toState s) := ⟨p.mode,p.input,p.len,p.output⟩
  apply hashInput_eq_mkQuery _ 4096 1 le_rfl _ q.input q.len (by decide) (by decide)
  intro i hi
  interval_cases i <;> simp [w,Result.toState_getMem,pair.res,memEval,Addr.eval,E.eval,
    BinOp.eval,p.input,pad,RingPair.words,RingWalk.limb,regs,extraRegs]

theorem readLinkValue (p : Port s) (h : Hash) :
    regs (readLink.res.toState (answer h s)) =
      Unary.decode (h (hashInput s)) (s.getReg .x3) := by
  let x := h (hashInput s)
  let z := answer h s
  have dst : z.getReg .x12 = 4160 := p.output
  have rad : z.getReg .x3 = s.getReg .x3 := rfl
  have mem := writeHash_getMem_words s x
  rw [p.output] at mem
  have lo : z.getMem 4160 = x.extractLsb' 0 64 := mem.1
  have mid : z.getMem 4168 = x.extractLsb' 64 64 := mem.2.1
  have hi : z.getMem 4176 = x.extractLsb' 128 64 := mem.2.2.1
  change regs (readLink.res.toState z) = Unary.decode x (s.getReg .x3)
  simp [regs,Result.toState_getReg,readLink.res,RegFile.get,E.eval,BinOp.eval,dst,rad,
    lo,mid,hi,Unary.decode]

theorem readPairValue (p : Port s) (h : Hash) :
    regs (readPair.res.toState (answer h s)) =
      Unary.decode (h (hashInput s)) (s.getReg .x3) := by
  let x := h (hashInput s)
  let z := answer h s
  have dst : z.getReg .x12 = 4160 := p.output
  have rad : z.getReg .x3 = s.getReg .x3 := rfl
  have mem := writeHash_getMem_words s x
  rw [p.output] at mem
  have lo : z.getMem 4160 = x.extractLsb' 0 64 := mem.1
  have mid : z.getMem 4168 = x.extractLsb' 64 64 := mem.2.1
  have hi : z.getMem 4176 = x.extractLsb' 128 64 := mem.2.2.1
  change regs (readPair.res.toState z) = Unary.decode x (s.getReg .x3)
  simp [regs,Result.toState_getReg,readPair.res,RegFile.get,E.eval,BinOp.eval,dst,rad,
    lo,mid,hi,Unary.decode]

#print axioms Value.regs_eq
#print axioms linkPacket
#print axioms pairPacket
#print axioms readLinkValue
#print axioms readPairValue
end Alias29.U2752.Signer.Scan.RingRows.Twin
