import Alias29DigestGateWords
import Alias29DigestGateCode
import OutputStores2752

/-! Check the quotient gate directly from the verifier HASH buffer.
All four words remain available in memory, including the 17 raw bits
discarded by the three shifts. -/
namespace Alias29.U2752.DigestGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Digest (good)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

structure Parsed (a : BitVec 256) (u : MachineState) : Prop where
  raw : u.getReg .x6 = unpackWord a 0
  first : u.getReg .x7 = v a
  second : u.getReg .x10 = w a
  third : u.getReg .x11 = z a
  combined : u.getReg .x13 = combine (v a) (z a)
  middle : u.getReg .x14 = rv64_divu (w a) 274941996890625
  carry : u.getReg .x15 = rv64_divu (combine (v a) (z a)) 75723
  valid : u.getReg .x16 = if good a then 1 else 0
  token : u.getReg .x17 = rv64_remu (combine (v a) (z a)) 75723

variable {im : Image} {s u : MachineState} {a : BitVec 256}

theorem Parsed.packet (out : Parsed a u) (h : good a) :
    let t := Uniform2752.Digest.layout ⟨a,h⟩
    (u.getReg .x17).toNat = t.2.val ∧
    (u.getReg .x15).toNat / 29 = t.1.2.1.val ∧
    (u.getReg .x14).toNat = t.1.2.2.2.2.2.val := by
  simp only [out.token, out.carry, out.middle]
  exact fields h

theorem parse (dst : s.getReg .x12 = 4160) (data : readBuffer s 4160 32 = a)
    (c : Constants s) : Parsed a (result s) := by
  have read := (Pack.read_iff s 4160 4 a (by decide) (by decide)).mp data
  have w0 : s.getMem 4160 = unpackWord a 0 := read 0 (by decide)
  have w1 : s.getMem (4160 + 8#64) = unpackWord a 1 := read 1 (by decide)
  have w2 : s.getMem (4160 + 16#64) = unpackWord a 2 := read 2 (by decide)
  have w3 : s.getMem (4160 + 24#64) = unpackWord a 3 := read 3 (by decide)
  constructor <;>
    simp only [result, SymState.toState_getReg, gate.res, RegFile.get, E.eval, BinOp.eval,
      dst, c.base, c.p, c.mid, c.top, c.limit, c.radix, w0, w1, w2, w3]
  all_goals first | rfl | exact flag_eq a

theorem run (here : CodeAt im s.pc code) (dst : s.getReg .x12 = 4160)
    (data : readBuffer s 4160 32 = a) (c : Constants s) :
    Steps im s 19 37 (result s) ∧ (result s).pc = s.pc + 76 ∧
    Parsed a (result s) ∧ RegsPreserved clobbered s (result s) ∧
    ∀ addr, (result s).getMem addr = s.getMem addr :=
  ⟨steps here dst, rfl, parse dst data c, regs s, mem s⟩

#print axioms Parsed.packet
#print axioms parse
#print axioms run
end Alias29.U2752.DigestGate
