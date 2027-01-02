import SignPathDispatch

/-! The instructions following each reveal either clear the pad
and call the next tree with the shifted tree index, or jump to ring. -/
namespace Alias29.U2752.Signer.Scan.Attached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {l : Layer} {r k i : Nat} {p : Lower.Pairs} {s t u : MachineState}

def advanceCost : Layer → Nat
  | .ht2 | .ht1 => 4
  | .ht0 => 1

def TreeCall (l : Layer) (shift : Nat) (s t : MachineState) :=
  t.pc = treePC l ∧ t.getReg .x1 = resultPC l ∧
  t.getReg .x11 = s.getMem 4320 >>> shift ∧ t.getMem 0x18f8 = 0

def Next (l : Layer) (s t : MachineState) :=
  match l with
  | .ht2 => TreeCall .ht1 19 s t
  | .ht1 => TreeCall .ht0 9 s t
  | .ht0 => t.pc = 0x69cc

def args1 : List (BitVec 32) := [0x02013423,0x81013583,0x0135d593]
def args0 : List (BitVec 32) := [0x02013423,0x81013583,0x0095d593]

abbrev next1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r11 := (.bin .srl (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))) (.c 19#64)) }, [(⟨(some (.reg .x2)), 40#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8, .valid ⟨(some (.reg .x2)), 40#64⟩ 8]⟩, (.c 0x1e0c#64), .fuel, 3, 3⟩
theorem next1 : (symRun {} args1 0x1e00 3) = some next1.res := by rfl
abbrev next0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r11 := (.bin .srl (.ld (.bin .add (.reg .x2) (.c 0xfffffffffffff810#64))) (.c 9#64)) }, [(⟨(some (.reg .x2)), 40#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff810#64⟩ 8, .valid ⟨(some (.reg .x2)), 40#64⟩ 8]⟩, (.c 0x1f70#64), .fuel, 3, 3⟩
theorem next0 : (symRun {} args0 0x1f64 3) = some next0.res := by rfl
abbrev toRing.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0x69cc#64), .jump, 1, 1⟩
theorem toRing : (symRun {} [0x1210406f] 0x20ac 1) = some toRing.res := by rfl

theorem advance (pc : s.pc = afterReveal l) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s (advanceCost l) (advanceCost l) t ∧ Next l s t ∧
      t.getReg .x2 = 0x18d0 ∧ ∀ x, x ≠ 0x18f8 → t.getMem x = s.getMem x := by
  cases l
  · have code : CodeAt image 0x1e00 args1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have go := symRun_sound next1 code s pc (by
      simp only [Result.obligs,next1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    have run := call (s := next1.res.toState s) (l := .ht1) rfl
    refine ⟨_,go.trans run,⟨rfl,rfl,?_,?_⟩,base,?_⟩
    · change s.getMem (s.getReg .x2 + 0xfffffffffffff810#64) >>> (19 : Nat) = _
      rw [base]; rfl
    · change (next1.res.toState s).getMem 0x18f8 = _
      simp only [Result.toState_getMem,next1.res,memEval,Addr.eval,E.eval,base]
      rfl
    · intro x hx
      change (next1.res.toState s).getMem x = _
      apply Result.toState_getMem_frame
      simp only [next1.res,List.mem_singleton]
      rintro y rfl
      simp only [Addr.eval,E.eval,base]
      exact hx
  · have code : CodeAt image 0x1f64 args0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have go := symRun_sound next0 code s pc (by
      simp only [Result.obligs,next0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]; decide)
    have run := call (s := next0.res.toState s) (l := .ht0) rfl
    refine ⟨_,go.trans run,⟨rfl,rfl,?_,?_⟩,base,?_⟩
    · change s.getMem (s.getReg .x2 + 0xfffffffffffff810#64) >>> (9 : Nat) = _
      rw [base]; rfl
    · change (next0.res.toState s).getMem 0x18f8 = _
      simp only [Result.toState_getMem,next0.res,memEval,Addr.eval,E.eval,base]
      rfl
    · intro x hx
      change (next0.res.toState s).getMem x = _
      apply Result.toState_getMem_frame
      simp only [next0.res,List.mem_singleton]
      rintro y rfl
      simp only [Addr.eval,E.eval,base]
      exact hx
  · have code : CodeAt image 0x20ac [0x1210406f] :=
      CodeAt.of_take (by decide) (by decide) (by decide) rfl
    exact ⟨_,symRun_sound toRing code s pc True.intro,rfl,base,fun _ _ => rfl⟩

theorem Next.shift (next : Next l u t) (same : u.getMem 4320 = s.getMem 4320) : Next l s t := by
  cases l with
  | ht2 | ht1 =>
    obtain ⟨pc,link,arg,pad⟩ := next
    exact ⟨pc,link,by rw [arg,same],pad⟩
  | ht0 => exact next

theorem mark_bounds (l : Layer) :
    0x70678 ≤ markBase l ∧ markBase l + 24*count l ≤ 0x70c90 := by
  cases l <;> decide

theorem revealed.keep (marks : revealed l s u)
    (frame : ∀ x, x ≠ 0x18f8 → t.getMem x = u.getMem x) : revealed l s t := by
  intro i hi
  have bound := mark_bounds l
  have saved (j : Nat) (hj : j ≤ 16) :
      t.getMem (Reveal.atN (markBase l+24*i+j)) = u.getMem (Reveal.atN (markBase l+24*i+j)) := by
    apply frame
    intro e
    have size : 0x70678 ≤ (Reveal.atN (markBase l+24*i+j)).toNat := by
      rw [Reveal.atN_nat (by omega)]; omega
    rw [e] at size; exact absurd size (by decide)
  obtain ⟨a,b,c⟩ := marks i hi
  exact ⟨(saved 0 (by decide)).trans a,(saved 8 (by decide)).trans b,(saved 16 (by decide)).trans c⟩

#print axioms advance
end Alias29.U2752.Signer.Scan.Attached
