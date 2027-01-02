import VerifierRowPacket

/-! The sibling HASH result is reduced at radix 131. The resulting node
and the unsigned comparison of the decremented serial with its base
determine the exact loop transition. -/
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

def decode (a : BitVec 256) : Label :=
  let d := rv64_remu (a.extractLsb' 128 64) 131
  ⟨a.extractLsb' 0 64,
   ((a.extractLsb' 64 64 <<< (7 : Nat)) >>> (7 : Nat)) ||| (d <<< (57 : Nat)),
   d >>> (7 : Nat)⟩

abbrev consume.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x3))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e3, r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.ite .ltu (.reg .x29) (.reg .x28) (.c 0x1bbc#64) (.c 0x1c20#64)), .branch, 10, 13⟩
theorem consume : (symRun {} (part 166 10) (pc 166) 10) = some consume.res := by rfl

variable {s t u : MachineState} {i n : Nat} {w : Word}

private theorem consumeAt (hp : u.pc = 7160) (p : Ports u)
    (a : BitVec 256) (read : ∀ j, j < 4 →
      u.getMem (4160 + BitVec.ofNat 64 (8*j)) = a.extractLsb' (64*j) 64) :
    ∃ v, Steps image u 10 13 v ∧ node v = decode a ∧
      v.pc = (if (u.getReg .x29).ult (u.getReg .x28) then 7100 else 7200) ∧
      v.getReg .x28 = u.getReg .x28 ∧ Kept u v := by
  have ok : consume.res.obligs u := by
    simp only [Result.obligs,consume.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.dest]
    decide
  have trace := run 166 10 consume (by decide) u hp ok
  have lo : u.getMem (u.getReg .x12) = a.extractLsb' 0 64 := by
    rw [p.dest]; exact read 0 (by decide)
  have mid : u.getMem (u.getReg .x12 + 8#64) = a.extractLsb' 64 64 := by
    rw [p.dest]; exact read 1 (by decide)
  have hi : u.getMem (u.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
    rw [p.dest]; exact read 2 (by decide)
  refine ⟨_,trace,?_,rfl,rfl,SymState.regsPreserved rfl u _,fun _ _ => rfl⟩
  simp only [node, Result.toState_getReg,consume.res,RegFile.get,E.eval,BinOp.eval,lo,mid,hi,p.radix]
  rfl

theorem Request.reply (r : Request s t (tag i w n)) (a : Cursor s i w (n+1))
    (hi : i < 46) (hn : n < 256) (ans : BitVec 256) :
    ∃ v, Steps image (writeHash t ans) 10 13 v ∧ Cursor v i w n ∧
      node v = decode ans ∧ Kept s v := by
  let u := writeHash t ans
  have dst := (r.kept.ports a.ports).dest
  have h : Kept t u := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro p hp
    unfold u
    rw [writeHash,dst]
    simp only [MachineState.getMem_setPC,MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide))]
  have hp : u.pc = 7160 := by change t.pc + 4 = _; rw [r.pc];rfl
  have read (j : Nat) (hj : j < 4) :
      u.getMem (4160 + BitVec.ofNat 64 (8*j)) = ans.extractLsb' (64*j) 64 := by
    unfold u
    rw [writeHash,dst]
    interval_cases j <;> rfl
  have past := r.kept.trans h
  obtain ⟨v,trace,eq,atNext,same,rest⟩ := consumeAt hp (past.ports a.ports) ans read
  have kept := past.trans rest
  have lane : u.getReg .x28 = tag i w n := r.lane
  rw [past.regs _ (by decide),a.base,lane] at atNext
  refine ⟨v,trace,⟨?_,kept.ports a.ports,(kept.regs _ (by decide)).trans a.base,
    same.trans lane⟩,eq,kept⟩
  rw [atNext,branch]
  simp only [after_base hi w hn]
  split <;> split <;> first | rfl | omega

#print axioms Request.reply
end Alias29.U2752.Verifier.RingSibling
