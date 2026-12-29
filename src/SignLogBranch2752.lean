import Alias29Reloc

/-! Transfer an ordinary run between two images sharing an instruction
window. A finite check follows both successors of every conditional
branch. Only the last instruction can leave the window indirectly. -/

namespace Alias29.U2752.SignerLog.Branch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

private def next (rest : Word → Bool) (pc : Word) (w : BitVec 32) : Bool :=
  match (decodeInstruction w).bind classify with
  | some (.alu ..) | some (.load ..) | some (.store ..) => rest (pc+4)
  | some (.branch _ _ _ off) => rest (pc+off) && rest (pc+4)
  | some (.jal _ off) => rest (pc+off)
  | _ => false

private theorem advance {rest : Word → Bool} {s t : MachineState} {i : Instruction}
    {w : BitVec 32} (dec : decodeInstruction w = some i)
    (step : ordinaryStep s i = some t) (ok : next rest s.pc w = true) :
    rest t.pc = true := by
  unfold next at ok
  rw [dec,Option.bind_some] at ok
  cases hm : classify i with
  | none => simp [hm] at ok
  | some m =>
    rw [classify_sound hm] at step
    rw [hm] at ok
    cases m with
    | alu | jal => cases step; exact ok
    | load | store =>
      simp only [Micro.exec] at step
      split at step
      · cases step; exact ok
      · cases step
    | branch op x y off =>
      cases step
      change (_ && _) = true at ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨taken,other⟩ := ok
      change rest (if op.eval (s.getReg x) (s.getReg y) then s.pc+off else s.pc+4) = true
      split <;> assumption
    | jalr => cases ok

/-- Check the fetches for at most k ordinary steps, starting at pc.
An empty path requires no memory or control-flow assumptions. -/
def covers (base : Word) (code : List (BitVec 32)) : Nat → Word → Bool
  | 0, _ => true
  | n+1, pc =>
    let j := (pc-base).toNat / 4
    decide (pc = base + BitVec.ofNat 64 (4*j)) &&
      match code[j]? with
      | none => false
      | some w => decide (n = 0) || next (covers base code n) pc w

theorem transfer {src dst : Image} {base : Word} {code : List (BitVec 32)}
    {s t : MachineState} {k c n : Nat} (old : CodeAt src base code)
    (new : CodeAt dst base code) (run : Steps src s k c t)
    (ok : covers base code n s.pc = true) (fits : k ≤ n) :
    Steps dst s k c t := by
  induction run generalizing n with
  | refl => exact .refl _
  | @step s t u i k c fetch step tail ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [covers] at ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨atPC,cont⟩ := ok
      have pc := of_decide_eq_true atPC
      cases get : code[(s.pc-base).toNat/4]? with
      | none => rw [get] at cont; cases cont
      | some w =>
        have dec := (CodeAt.fetch_at old _ _ get s pc).symm.trans fetch
        refine .step ((CodeAt.fetch_at new _ _ get s pc).trans dec) step
          (ih ?_ (Nat.le_of_succ_le_succ fits))
        by_cases h : n = 0
        · rw [h,covers]
        apply advance dec step
        simpa only [get,decide_eq_false h,Bool.false_or] using cont

#print axioms transfer
end Alias29.U2752.SignerLog.Branch
