import SymIrAbbrev2752
import VerifierImage2752

/-! Symbolic execution of the verifier between the digest gate and
`ringDigits`. Use straight-line blocks for the data-dependent branches,
then follow each fixed jump path in the full image. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def part (off len : ℕ) := ((entry ++ position).drop (68 + off)).take len

private theorem headAt : CodeAt image 4096#64 (entry ++ position) := by
  apply CodeAt.of_append (pre := [])
    (post := ringDigits ++ unpack ++ ring ++ owner ++ layers ++ top ++ compareKey)
  · simp only [image, code, List.nil_append, List.append_assoc]
  · rfl
  · decide +kernel

theorem partAt (off len : ℕ) (h : off + len ≤ 90) :
    CodeAt image (4096#64 + BitVec.ofNat 64 (4 * (68 + off))) (part off len) := by
  exact CodeAt.sub headAt (68 + off) len
    (by rw [show (entry ++ position).length = 158 by decide +kernel]; omega)

abbrev test.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x16) (.c 0#64) (.c 0x1120#64) (.c 0x1114#64)), .branch, 1, 1⟩
theorem test : (symRun {} (part 0 1) 4368#64 1) = some test.res := by rfl
abbrev deny.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 1), r10 := (eC 1) }, [], []⟩, (eC 0x111c), .ecall, 2, 2⟩
theorem deny : (symRun {} (part 1 3) 4372#64 3) = some deny.res := by rfl
abbrev prepare.res : Result :=
  let e0 := (bR (eR .x6) (eC 18))
  let e1 := (bN e0 (eC 127))
  let e2 := (.bin .remu (eR .x7) (eC 39))
  let e3 := (bL e2 (eC 7))
  let e4 := (bR (eR .x6) (eC 25))
  let e5 := (bN e4 (eC 15))
  ⟨⟨{ RegFile.init with r5 := (eC 0x1000), r6 := e1, r7 := e3, r8 := (eC 0x1380), r9 := (bA (bA (bM (bA (bA (bM (.bin .remu (eR .x15) (eC 29)) (eC 0x870)) (bL (.bin .remu (.bin .divu (eR .x7) (eC 39)) (eC 135)) (eC 4))) e5) (eC 0x1380)) e3) e1), r10 := e5, r13 := (bN (bR (eR .x6) (eC 9)) (eC 0x1ff)) }, [(⟨none, 0x1120#64⟩, (eR .x17))], []⟩, (eC 0x118c), .fuel, 27, 45⟩
theorem prepare : (symRun {} (part 4 27) 4384#64 27) = some prepare.res := by rfl
abbrev check0.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (eC 0xd4ce200) }, [], []⟩, (.ite .ltu (eR .x9) (eC 0xd4ce200) (eC 0x124c) (eC 0x1198)), .branch, 3, 3⟩
theorem check0 : (symRun {} (part 31 3) 4492#64 3) = some check0.res := by rfl
abbrev check1.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (eC 0xdc9ce00) }, [], []⟩, (.ite .ltu (eR .x9) (eC 0xdc9ce00) (eC 0x1218) (eC 0x11a4)), .branch, 3, 3⟩
theorem check1 : (symRun {} (part 34 3) 4504#64 3) = some check1.res := by rfl
abbrev check2.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (eC 0x127afa00) }, [], []⟩, (.ite .ltu (eR .x9) (eC 0x127afa00) (eC 0x11e4) (eC 0x11b0)), .branch, 3, 3⟩
theorem check2 : (symRun {} (part 37 3) 4516#64 3) = some check2.res := by rfl

-- The latter three paths have one, two or three jumps to reach the join.
abbrev box0.res : Result :=
  let e0 := (.bin .divu (eR .x9) (eC 0x2e9))
  ⟨⟨{ RegFile.init with r8 := (eC 0), r9 := e0, r12 := (.bin .divu e0 (eC 0x3c0)), r16 := (.bin .remu e0 (eC 0x3c0)) }, [((mA .x5 0x128), (eC 0))], [.valid (mA .x5 0x128) 8]⟩, (eC 0x1278), .fuel, 11, 20⟩
theorem box0 : (pathRun {} image 4728#64 11 4684#64 SymState.init) = some box0.res := by rfl
abbrev box1.res : Result :=
  let e0 := (bA (eR .x9) (eC 0xfffffffff2b31e00))
  let e1 := (.bin .divu e0 (eC 0x334))
  ⟨⟨{ RegFile.init with r8 := (eC 1), r9 := e1, r12 := (.bin .divu e1 (eC 32)), r16 := (bA (.bin .remu e1 (eC 32)) (eC 0x3c0)) }, [((mA .x5 0x128), (eC 1))], [.valid (mA .x5 0x128) 8]⟩, (eC 0x1278), .fuel, 13, 22⟩
theorem box1 : (pathRun {} image 4728#64 13 4632#64 SymState.init) = some box1.res := by rfl
abbrev box2.res : Result :=
  let e0 := (bA (eR .x9) (eC 0xfffffffff2363200))
  let e1 := (.bin .divu e0 (eC 0x334))
  ⟨⟨{ RegFile.init with r8 := (eC 2), r9 := e1, r12 := (bA (.bin .divu e1 (eC 0x3c0)) (eC 0x138)), r16 := (.bin .remu e1 (eC 0x3c0)) }, [((mA .x5 0x128), (eC 2))], [.valid (mA .x5 0x128) 8]⟩, (eC 0x1278), .fuel, 14, 23⟩
theorem box2 : (pathRun {} image 4728#64 14 4580#64 SymState.init) = some box2.res := by rfl
abbrev box3.res : Result :=
  let e0 := (bA (eR .x9) (eC 0xffffffffed850600))
  let e1 := (.bin .divu e0 (eC 0x33c))
  ⟨⟨{ RegFile.init with r8 := (eC 3), r9 := e1, r12 := (bA (.bin .divu e1 (eC 32)) (eC 0x138)), r16 := (bA (.bin .remu e1 (eC 32)) (eC 0x3c0)) }, [((mA .x5 0x128), (eC 3))], [.valid (mA .x5 0x128) 8]⟩, (eC 0x1278), .fuel, 15, 24⟩
theorem box3 : (pathRun {} image 4728#64 15 4528#64 SymState.init) = some box3.res := by rfl

theorem path {s : MachineState} {fuel : ℕ} {pc : Word} {r : Result}
    (cert : pathRun {} image 4728#64 fuel pc SymState.init = some r)
    (here : s.pc = pc) (ok : r.obligs s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  have run := (pathRun_sound {} image 4728#64 s fuel pc SymState.init r cert
    ((Oblig.all_iff _ _).mp ok)).1
  rwa [← here, SymState.init_toState] at run

#print axioms partAt
#print axioms test
#print axioms deny
#print axioms prepare
#print axioms check0
#print axioms check1
#print axioms check2
#print axioms box0
#print axioms box1
#print axioms box2
#print axioms box3
#print axioms path
end Alias29.U2752.Verifier.Locate
