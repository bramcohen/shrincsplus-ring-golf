import SignLogHT3LivePrice2752

/-! Fixed-price return transport from e05876c695.
See docs/reduction/KeyedTopWitness2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {im : Image} {h : Hash} {s t u : MachineState} {i : Instruction}
    {n k c b o : Nat} {post final : MachineState → Prop}

private def Until (im : Image) (h : Hash) (final : MachineState → Prop)
    (s : MachineState) (b o : ℕ) : Prop :=
  ∀ ⦃t n⦄, LivePath im h s t n → final t → FixedSegment im h final s b o

private theorem until_step (op : fetch im s = some i) (run : ordinaryStep s i = some t)
    (tail : Until im h final t b o) : Until im h final s b (instructionCycles i + o) := by
  intro u k path done
  cases path with
  | refl => exact (FixedSegment.next done).weaken (Nat.zero_le _) (Nat.zero_le _)
  | step _ op' run' rest =>
    rw [op] at op'
    cases Option.some.inj op'
    rw [run] at run'
    cases Option.some.inj run'
    have one : Steps im s 1 (instructionCycles i) t :=
      .step op run (.refl _)
    exact .steps one (tail rest done)
  | hash _ op' _ _ _ =>
    rw [op] at op'
    exact absurd (Option.some.inj op') (ordinaryStep_ne_ecall run)

private theorem until_steps (run : Steps im s k c t)
    (tail : Until im h final t b o) : Until im h final s b (c+o) := by
  induction run with
  | refl => simpa using tail
  | step op run _ ih =>
    rw [Nat.add_assoc]
    exact until_step op run (ih tail)

/-- A separate price ending at the return PC also pays for the first
    return carrying the stronger postcondition on the observed path. -/
theorem LivePath.retarget_fixedSegment (live : LivePath im h s t n)
    (done : final t)
    (run : FixedSegment im h post s b o) (ends : ∀ v, post v → v.pc = 0x1010) : FixedSegment im h final s b o := by
  suffices Until im h final s b o from this live done
  clear live done
  induction run with
  | next hp =>
    intro u k path result
    cases path with
    | refl => exact .next result
    | step go _ _ _ | hash go _ _ _ _ => exact absurd (ends _ hp) go
  | closed path => exact fun _ _ _ _ => .closed path
  | steps path _ ih => exact until_steps path ih
  | hash op mode valid _ ih =>
    intro u k path result
    cases path with
    | refl => exact (FixedSegment.next result).weaken (Nat.zero_le _) (Nat.zero_le _)
    | step _ f step _ =>
      rw [op] at f
      exact absurd (Option.some.inj f).symm (ordinaryStep_ne_ecall step)
    | hash _ _ _ _ rest => exact .hash op mode valid (ih rest result)
  | weaken _ hb ho ih => exact fun _ _ path result => (ih path result).weaken hb ho

#print axioms until_step
#print axioms until_steps
#print axioms LivePath.retarget_fixedSegment
end Alias29.U2752.SignerLog.HT3Return
