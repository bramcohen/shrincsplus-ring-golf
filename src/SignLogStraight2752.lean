import Alias29Rv

/-! Transfer an ordinary run across a shared block of instructions.
The last instruction may branch or return outside the block. -/
namespace Alias29.U2752.SignerLog.Straight
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

def linear (x : BitVec 32) : Bool :=
  match (decodeInstruction x).bind classify with
  | some (.alu ..) | some (.load ..) | some (.store ..) => true
  | _ => false

private theorem advance {s t : MachineState} {i : Instruction} {x : BitVec 32}
    (dec : decodeInstruction x = some i) (ok : linear x = true)
    (step : ordinaryStep s i = some t) : t.pc = s.pc + 4 := by
  unfold linear at ok
  rw [dec,Option.bind_some] at ok
  cases hm : classify i with
  | none => simp [hm] at ok
  | some m =>
    rw [classify_sound hm] at step
    rw [hm] at ok
    cases m with
    | alu => cases step; rfl
    | load | store =>
      simp only [Micro.exec] at step
      split at step
      · cases step; rfl
      · cases step
    | _ => cases ok

/-- Only instructions followed by another step in the block must
advance the PC by four. Both images execute exactly the same states. -/
theorem transfer {src dst : Image} {s t : MachineState} {k c : Nat}
    {pc : Word} {code : List (BitVec 32)}
    (old : CodeAt src pc code) (new : CodeAt dst pc code)
    (line : code.dropLast.all linear = true)
    (start : s.pc = pc) (run : Steps src s k c t) (fits : k ≤ code.length) :
    Steps dst s k c t := by
  induction run generalizing code pc with
  | refl => exact .refl _
  | @step s t u i k c fetch step tail ih =>
    cases code with
    | nil => simp at fits
    | cons x xs =>
      have dec := (old.fetch s start).symm.trans fetch
      refine .step ((new.fetch s start).trans dec) step ?_
      cases xs with
      | nil =>
        simp only [List.length_cons,List.length_nil] at fits
        have zero : k = 0 := by omega
        subst k
        cases tail
        exact .refl _
      | cons y ys =>
        simp only [List.dropLast_cons_cons,List.all_cons,Bool.and_eq_true] at line
        exact ih old.tail new.tail line.2 ((advance dec line.1 step).trans (by rw [start]))
          (Nat.le_of_succ_le_succ fits)

#print axioms transfer
end Alias29.U2752.SignerLog.Straight
