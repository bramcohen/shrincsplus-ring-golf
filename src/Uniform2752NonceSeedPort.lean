import SignLogRingReadRaw2752
/-! See docs/reduction/NonceCount2752.md. -/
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

def keyRegs (s : MachineState) : Node := ⟨s.getMem 16,s.getMem 24,0⟩

theorem seedPacket (p : Port s) (pad : s.getMem 4112 = 0) :
    hashInput (seed.res.toState s) =
      Unary.query (s.getMem 4096) (Unary.tag (s.getReg .x4) 35) (keyRegs s) := by
  have q : Port (seed.res.toState s) := ⟨p.mode,p.input,p.len,p.output⟩
  apply hashInput_eq_mkQuery _ 4096 1 le_rfl _ q.input q.len (by decide) (by decide)
  intro i hi
  interval_cases i <;> simp [w,Result.toState_getMem,seed.res,memEval,Addr.eval,E.eval,
    BinOp.eval,p.input,pad,Unary.words,Unary.tag,keyRegs] <;> rfl

theorem readSeedValue (p : Port s) (h : Hash) :
    regs (readSeed.res.toState (answer h s)) =
      ⟨(h (hashInput s)).extractLsb' 0 64,(h (hashInput s)).extractLsb' 64 64,0⟩ := by
  let x := h (hashInput s)
  let z := answer h s
  have dst : z.getReg .x12 = 4160 := p.output
  have mem := writeHash_getMem_words s x
  rw [p.output] at mem
  have lo : z.getMem 4160 = x.extractLsb' 0 64 := mem.1
  have mid : z.getMem 4168 = x.extractLsb' 64 64 := mem.2.1
  change regs (readSeed.res.toState z) = ⟨x.extractLsb' 0 64,x.extractLsb' 64 64,0⟩
  simp [regs,Result.toState_getReg,readSeed.res,RegFile.get,E.eval,BinOp.eval,dst,lo,mid]

#print axioms seedPacket
#print axioms readSeedValue
end Alias29.U2752.Signer.Scan.RingRows.Twin
