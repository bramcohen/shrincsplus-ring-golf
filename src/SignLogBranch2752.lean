import Alias29Reloc

/-! Transfer an ordinary run along shared instructions. Check both
successors at conditional branches, retaining only paths of the proved
length with the proved exit PC. The source window may extend beyond
the part installed in the destination. -/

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

/-- Follow the source instructions. Once a word differs or is missing
in the destination, the path must finish at a different PC.
The check fails on indirect jumps because the target is unknown. -/
def covers (base : Word) (code installed : List (BitVec 32)) (exitPC : Word) :
    Nat → Bool → Word → Bool
  | 0, same, pc => same || pc != exitPC
  | n+1, same, pc =>
    let j := (pc-base).toNat / 4
    decide (pc = base + BitVec.ofNat 64 (4*j)) &&
      match code[j]? with
      | none => false
      | some w => next (covers base code installed exitPC n (same && installed[j]? == some w)) pc w

theorem transfer {src dst : Image} {base exitPC : Word} {code installed : List (BitVec 32)}
    {s t : MachineState} {k c : Nat} (old : CodeAt src base code)
    (new : CodeAt dst base installed) (run : Steps src s k c t) (finish : t.pc = exitPC)
    (ok : covers base code installed exitPC k true s.pc = true) : Steps dst s k c t := by
  subst exitPC
  suffices ∀ same, covers base code installed t.pc k same s.pc = true →
      same = true ∧ Steps dst s k c t from (this true ok).2
  clear ok
  induction run with
  | refl => intro same pass; exact ⟨by simpa [covers] using pass, .refl _⟩
  | @step s t u i k c fetch step tail ih =>
    intro same pass
    rw [covers,Bool.and_eq_true] at pass
    obtain ⟨atPC,cont⟩ := pass
    have pc := of_decide_eq_true atPC
    cases get : code[(s.pc-base).toNat/4]? with
    | none => rw [get] at cont; cases cont
    | some w =>
      have dec := (CodeAt.fetch_at old _ _ get s pc).symm.trans fetch
      rw [get] at cont
      obtain ⟨agree,rest⟩ := ih (same && installed[(s.pc-base).toNat/4]? == some w)
        (advance dec step cont)
      rw [Bool.and_eq_true,beq_iff_eq] at agree
      exact ⟨agree.1,.step ((CodeAt.fetch_at new _ _ agree.2 s pc).trans dec) step rest⟩

#print axioms transfer
end Alias29.U2752.SignerLog.Branch
