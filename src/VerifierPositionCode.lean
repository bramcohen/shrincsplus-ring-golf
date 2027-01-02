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
abbrev deny.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 1#64) }, [], []⟩, (.c 0x111c#64), .ecall, 2, 2⟩
theorem deny : (symRun {} (part 1 3) 4372#64 3) = some deny.res := by rfl
abbrev prepare.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x6) (.c 18#64))
  let e1 : E := (.bin .and e0 (.c 127#64))
  let e2 : E := (.bin .remu (.reg .x7) (.c 39#64))
  let e3 : E := (.bin .sll e2 (.c 7#64))
  let e4 : E := (.bin .srl (.reg .x6) (.c 25#64))
  let e5 : E := (.bin .and e4 (.c 15#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0x1000#64), r6 := e1, r7 := e3, r8 := (.c 0x1380#64), r9 := (.bin .add (.bin .add (.bin .mul (.bin .add (.bin .add (.bin .mul (.bin .remu (.reg .x15) (.c 29#64)) (.c 0x870#64)) (.bin .sll (.bin .remu (.bin .divu (.reg .x7) (.c 39#64)) (.c 135#64)) (.c 4#64))) e5) (.c 0x1380#64)) e3) e1), r10 := e5, r13 := (.bin .and (.bin .srl (.reg .x6) (.c 9#64)) (.c 0x1ff#64)) }, [(⟨none, 0x1120#64⟩, (.reg .x17))], []⟩, (.c 0x118c#64), .fuel, 27, 45⟩
theorem prepare : (symRun {} (part 4 27) 4384#64 27) = some prepare.res := by rfl
abbrev check0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0xd4ce200#64) }, [], []⟩, (.ite .ltu (.reg .x9) (.c 0xd4ce200#64) (.c 0x124c#64) (.c 0x1198#64)), .branch, 3, 3⟩
theorem check0 : (symRun {} (part 31 3) 4492#64 3) = some check0.res := by rfl
abbrev check1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0xdc9ce00#64) }, [], []⟩, (.ite .ltu (.reg .x9) (.c 0xdc9ce00#64) (.c 0x1218#64) (.c 0x11a4#64)), .branch, 3, 3⟩
theorem check1 : (symRun {} (part 34 3) 4504#64 3) = some check1.res := by rfl
abbrev check2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0x127afa00#64) }, [], []⟩, (.ite .ltu (.reg .x9) (.c 0x127afa00#64) (.c 0x11e4#64) (.c 0x11b0#64)), .branch, 3, 3⟩
theorem check2 : (symRun {} (part 37 3) 4516#64 3) = some check2.res := by rfl

-- The latter three paths have one, two or three jumps to reach the join.
abbrev box0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .divu (.reg .x9) (.c 0x2e9#64))
  ⟨⟨{ RegFile.init with r8 := (.c 0#64), r9 := e0, r12 := (.bin .divu e0 (.c 0x3c0#64)), r16 := (.bin .remu e0 (.c 0x3c0#64)) }, [(⟨(some (.reg .x5)), 0x128#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x5)), 0x128#64⟩ 8]⟩, (.c 0x1278#64), .fuel, 11, 20⟩
theorem box0 : (pathRun {} image 4728#64 11 4684#64 SymState.init) = some box0.res := by rfl
abbrev box1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 0xfffffffff2b31e00#64))
  let e1 : E := (.bin .divu e0 (.c 0x334#64))
  ⟨⟨{ RegFile.init with r8 := (.c 1#64), r9 := e1, r12 := (.bin .divu e1 (.c 32#64)), r16 := (.bin .add (.bin .remu e1 (.c 32#64)) (.c 0x3c0#64)) }, [(⟨(some (.reg .x5)), 0x128#64⟩, (.c 1#64))], [.valid ⟨(some (.reg .x5)), 0x128#64⟩ 8]⟩, (.c 0x1278#64), .fuel, 13, 22⟩
theorem box1 : (pathRun {} image 4728#64 13 4632#64 SymState.init) = some box1.res := by rfl
abbrev box2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 0xfffffffff2363200#64))
  let e1 : E := (.bin .divu e0 (.c 0x334#64))
  ⟨⟨{ RegFile.init with r8 := (.c 2#64), r9 := e1, r12 := (.bin .add (.bin .divu e1 (.c 0x3c0#64)) (.c 0x138#64)), r16 := (.bin .remu e1 (.c 0x3c0#64)) }, [(⟨(some (.reg .x5)), 0x128#64⟩, (.c 2#64))], [.valid ⟨(some (.reg .x5)), 0x128#64⟩ 8]⟩, (.c 0x1278#64), .fuel, 14, 23⟩
theorem box2 : (pathRun {} image 4728#64 14 4580#64 SymState.init) = some box2.res := by rfl
abbrev box3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 0xffffffffed850600#64))
  let e1 : E := (.bin .divu e0 (.c 0x33c#64))
  ⟨⟨{ RegFile.init with r8 := (.c 3#64), r9 := e1, r12 := (.bin .add (.bin .divu e1 (.c 32#64)) (.c 0x138#64)), r16 := (.bin .add (.bin .remu e1 (.c 32#64)) (.c 0x3c0#64)) }, [(⟨(some (.reg .x5)), 0x128#64⟩, (.c 3#64))], [.valid ⟨(some (.reg .x5)), 0x128#64⟩ 8]⟩, (.c 0x1278#64), .fuel, 15, 24⟩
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
