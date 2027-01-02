import VerifierDivideSpan
import VerifierCombine2752

/-! Division at the second unpack loop and the check on the quotient
after the last iteration. All four profiles have the same last descriptor. -/
namespace Alias29.U2752.Verifier.PathDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FirstDivide
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {s t : MachineState} {m d x : Nat}

theorem divide_at : CodeAt image 6224 divide :=
  CodeAt.sub CopyHigh.unpack_at 92 17 (by decide +kernel)

theorem extract_at : CodeAt image 6292 extract :=
  CodeAt.sub CopyHigh.unpack_at 109 18 (by decide +kernel)

/-- A path division uses the same active span and trim as a fixed-field division. -/
theorem run (pc : s.pc = 6224) (a : Active s m x) (hd : 0 < d) (bound : d ≤ 2^28)
    (valid : accessValid (s.getReg .x12) 8 = true)
    (read : s.getMem (s.getReg .x12) = BitVec.ofNat 64 d) :
    ∃ t, Steps image s (instructions m (x/d)) (cycles m (x/d)) t ∧ Divided s t m d x 6292 :=
  runAt divide_at pc a hd bound valid read

/-- x26 holds the OR of the quotient limbs. A zero skips the rejecting exit. -/
theorem test (pc : s.pc = 6480) :
    Steps image s 1 1 (s.setPC (if s.getReg .x26 = 0 then 6496 else 6484)) := by
  have code : CodeAt image 6480 [branch 0 26 0 4] :=
    CodeAt.sub CopyHigh.unpack_at 156 1 (by decide +kernel)
  have ins : fetch image s = some (.base (.BEQ .x26 .x0 16)) :=
    (code.fetch _ pc).trans rfl
  refine .step ins ?_ (.refl _)
  rw [classify_sound (m := .branch .eq .x26 .x0 16) rfl, Micro.exec, CmpOp.eval, pc]
  simp only [show s.getReg .x0 = 0 from rfl, beq_iff_eq]
  rfl

theorem ring_at : CodeAt image 6496 ring := by
  apply CodeAt.of_append (pre := entry ++ position ++ ringDigits ++ unpack)
    (post := owner ++ layers ++ top ++ compareKey)
  · simp only [image, code, List.append_assoc]
  · decide +kernel
  · decide +kernel

abbrev deny.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 1#64) }, [], []⟩, (.c 0x195c#64), .ecall, 2, 2⟩
theorem deny : (symRun {} reject 6484 3) = some deny.res := by rfl

structure Rejected (s t : MachineState) : Prop where
  steps : Steps image s 3 3 t
  pc : t.pc = 6492
  halt : fetch image t = some (.base .ECALL)
  mode : t.getReg .x5 = 1
  status : t.getReg .x10 = 1
  regs : RegsPreserved [.x5,.x10] s t
  mem : ∀ p, t.getMem p = s.getMem p

theorem stop (pc : s.pc = 6480) (nonzero : s.getReg .x26 ≠ 0) :
    ∃ t, Rejected s t := by
  have head := test pc
  rw [if_neg nonzero] at head
  have code : CodeAt image 6484 reject := CodeAt.sub CopyHigh.unpack_at 157 3 (by decide +kernel)
  let u := s.setPC 6484
  have tail := symRun_sound deny code u rfl trivial
  exact ⟨_, head.trans tail, rfl, symRun_ecall deny code u trivial rfl,
    rfl, rfl, SymState.regsPreserved (st := deny.res.st) (by decide) u _,
    SymState.memEq_of_nil (st := deny.res.st) rfl u _⟩

theorem Rejected.execute (r : Rejected s t) (fuel : Nat) :
    Riscv.execute image (fuel + 4) s = pure ⟨.failure, t, 4, 0⟩ := by
  rw [show fuel + 4 = fuel + 1 + 3 from rfl, r.steps.execute,
    execute_halt fuel r.halt r.mode, r.status, map_pure]
  rfl

def ptr (k : Fin 4) := Combine.slot paths (36*k.val+35)

theorem last_descriptor : ∀ k : Fin 4,
    (pathRow k.val).drop (4*35) = [33536, 20288, 104, 256] := by decide +kernel

/-- The last descriptor in the selected profile, with the output pointer at slot 35.
The variable x is the dividend at this visit, before division by 33536. -/
structure Entry (s : MachineState) (k : Fin 4) (m x : Nat) : Prop where
  pc : s.pc = 6224
  active : Active s m x
  desc : s.getReg .x12 = ptr k
  out : s.getReg .x13 = Combine.slot 0x5000 35
  lim : s.getReg .x14 = Combine.slot 0x5000 36
  radix : s.getMem (ptr k) = 33536
  pos : s.getMem (ptr k + 8) = 20288
  width : s.getMem (ptr k + 16) = 104
  modulus : s.getMem (ptr k + 24) = 256

#print axioms run
#print axioms test
#print axioms ring_at
#print axioms stop
#print axioms Rejected.execute
#print axioms last_descriptor
end Alias29.U2752.Verifier.PathDivide
