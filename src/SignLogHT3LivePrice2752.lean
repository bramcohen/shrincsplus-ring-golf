import VerificationFixedHash
import InstructionCyclesPositive

/-! See docs/reduction/SignLogHT3AbstractRoot2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

/-- Only instruction sources must avoid the return PC. -/
inductive LivePath (im : Image) (h : Hash) : MachineState → MachineState → Nat → Prop where
  | refl {s} : LivePath im h s s 0
  | step {s t u i n} (go : s.pc ≠ 0x1010) (op : fetch im s = some i)
      (run : ordinaryStep s i = some t) (tail : LivePath im h t u n) :
      LivePath im h s u (n+1)
  | hash {s u n} (go : s.pc ≠ 0x1010) (op : fetch im s = some (.base .ECALL))
      (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
      (tail : LivePath im h (writeHash s (h (hashInput s))) u n) :
      LivePath im h s u (n+1)

variable {im : Image} {h : Hash} {s t u : MachineState} {i : Instruction}
  {n m k c b o : Nat}

theorem LivePath.trans (a : LivePath im h s t n) (d : LivePath im h t u m) :
    LivePath im h s u (n+m) := by
  induction a with
  | refl => simpa using d
  | step go op run _ ih =>
    rw [Nat.succ_add]
    exact .step go op run (ih d)
  | hash go op mode valid _ ih =>
    rw [Nat.succ_add]
    exact .hash go op mode valid (ih d)

private def Bound (im : Image) (h : Hash) (s : MachineState) (k : Nat) :=
  ∀ ⦃t n⦄, LivePath im h s t n → n ≤ k

private theorem price_step (op : fetch im s = some i) (run : ordinaryStep s i = some t)
    (tail : Bound im h t k) : Bound im h s (instructionCycles i + k) := by
  intro u n path
  cases path with
  | refl => exact Nat.zero_le _
  | step _ op' run' rest =>
    rw [op] at op'
    cases Option.some.inj op'
    rw [run] at run'
    cases Option.some.inj run'
    have := tail rest
    have := instructionCycles_pos i
    omega
  | hash _ op' _ _ _ =>
    rw [op] at op'
    exact absurd (Option.some.inj op') (ordinaryStep_ne_ecall run)

private theorem price_steps (path : Steps im s n c t) (tail : Bound im h t k) :
    Bound im h s (c+k) := by
  induction path with
  | refl => simpa using tail
  | step op run _ ih =>
    rw [Nat.add_assoc]
    exact price_step op run (ih tail)

private theorem price_hash (op : fetch im s = some (.base .ECALL))
    (tail : Bound im h (writeHash s (h (hashInput s))) k) :
    Bound im h s ((hashInput s).blocks + k) := by
  intro u n path
  cases path with
  | refl => exact Nat.zero_le _
  | step _ op' run _ =>
    rw [op] at op'
    exact absurd (Option.some.inj op').symm (ordinaryStep_ne_ecall run)
  | hash _ _ _ _ rest =>
    have := tail rest
    unfold Query.blocks
    omega

private theorem closed_bound (path : Segment im (fun _ => False) s b o) :
    Bound im h s (b+o) := by
  induction path with
  | next no => contradiction
  | miss op =>
    intro u n p
    cases p with
    | refl => exact Nat.zero_le _
    | step _ f _ _ | hash _ f _ _ _ => rw [op] at f; contradiction
  | fault op ne fault =>
    intro u n p
    cases p with
    | refl => exact Nat.zero_le _
    | step _ f run _ =>
      rw [op] at f
      cases Option.some.inj f
      rw [fault] at run
      contradiction
    | hash _ f _ _ _ => rw [op] at f; exact absurd (Option.some.inj f) ne
  | stop op bad =>
    intro u n p
    cases p with
    | refl => exact Nat.zero_le _
    | step _ f run _ =>
      rw [op] at f
      exact absurd (Option.some.inj f).symm (ordinaryStep_ne_ecall run)
    | hash _ _ mode valid _ => simp [mode,valid] at bad
  | steps run _ ih =>
    rw [Nat.add_left_comm]
    exact price_steps run ih
  | @hash s _ _ op _ _ _ ih =>
    rw [Nat.add_assoc]
    exact price_hash op (ih (h (hashInput s)))
  | weaken _ hb ho ih => exact fun _ _ path => (ih path).trans (Nat.add_le_add hb ho)

theorem LivePath.priced {post : MachineState → Prop}
    (live : LivePath im h s t n) (run : FixedSegment im h post s b o)
    (ends : ∀ v, post v → v.pc = 0x1010) : n ≤ b+o := by
  suffices Bound im h s (b+o) from this live
  clear live
  induction run with
  | next hp =>
    intro u k path
    cases path with
    | refl => exact Nat.zero_le _
    | step go _ _ _ | hash go _ _ _ _ => exact absurd (ends _ hp) go
  | closed path => exact closed_bound path
  | steps path _ ih =>
    rw [Nat.add_left_comm]
    exact price_steps path ih
  | hash op _ _ _ ih =>
    rw [Nat.add_assoc]
    exact price_hash op ih
  | weaken _ hb ho ih => exact fun _ _ path => (ih path).trans (Nat.add_le_add hb ho)

#print axioms LivePath.trans
#print axioms LivePath.priced
end Alias29.U2752.SignerLog.HT3Return
