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

abbrev test.res : Result := eval% ((symRun {} (part 0 1) 4368#64 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem test : (symRun {} (part 0 1) 4368#64 1) = some test.res := Eq.refl (some test.res)
#print axioms test
abbrev deny.res : Result := eval% ((symRun {} (part 1 3) 4372#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem deny : (symRun {} (part 1 3) 4372#64 3) = some deny.res := Eq.refl (some deny.res)
#print axioms deny
abbrev prepare.res : Result := eval% ((symRun {} (part 4 27) 4384#64 27).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem prepare : (symRun {} (part 4 27) 4384#64 27) = some prepare.res := Eq.refl (some prepare.res)
#print axioms prepare
abbrev check0.res : Result := eval% ((symRun {} (part 31 3) 4492#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem check0 : (symRun {} (part 31 3) 4492#64 3) = some check0.res := Eq.refl (some check0.res)
#print axioms check0
abbrev check1.res : Result := eval% ((symRun {} (part 34 3) 4504#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem check1 : (symRun {} (part 34 3) 4504#64 3) = some check1.res := Eq.refl (some check1.res)
#print axioms check1
abbrev check2.res : Result := eval% ((symRun {} (part 37 3) 4516#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem check2 : (symRun {} (part 37 3) 4516#64 3) = some check2.res := Eq.refl (some check2.res)
#print axioms check2

-- The latter three paths have one, two or three jumps to reach the join.
abbrev box0.res : Result := eval% ((pathRun {} image 4728#64 11 4684#64 SymState.init).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem box0 : (pathRun {} image 4728#64 11 4684#64 SymState.init) = some box0.res := Eq.refl (some box0.res)
#print axioms box0
abbrev box1.res : Result := eval% ((pathRun {} image 4728#64 13 4632#64 SymState.init).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem box1 : (pathRun {} image 4728#64 13 4632#64 SymState.init) = some box1.res := Eq.refl (some box1.res)
#print axioms box1
abbrev box2.res : Result := eval% ((pathRun {} image 4728#64 14 4580#64 SymState.init).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem box2 : (pathRun {} image 4728#64 14 4580#64 SymState.init) = some box2.res := Eq.refl (some box2.res)
#print axioms box2
abbrev box3.res : Result := eval% ((pathRun {} image 4728#64 15 4528#64 SymState.init).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem box3 : (pathRun {} image 4728#64 15 4528#64 SymState.init) = some box3.res := Eq.refl (some box3.res)
#print axioms box3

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
