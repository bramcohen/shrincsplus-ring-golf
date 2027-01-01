import SignLogHT3LivePrice2752

/-! Retain a fixed segment's price while strengthening the return postcondition. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

private theorem steps_retarget {im : Image} {h : Hash} {Q : MachineState → Prop}
    {s t u : MachineState} {k c n b o : Nat}
    (st : Steps im s k c t) (live : LivePath im h s u n) (hit : Q u)
    (cont : ∀ m, LivePath im h t u m → FixedSegment im h Q t b o) :
    FixedSegment im h Q s b (c+o) := by
  induction st generalizing n with
  | refl => simpa using cont n live
  | step op run _ ih =>
    cases live with
    | refl => exact (FixedSegment.next hit).weaken (Nat.zero_le _) (Nat.zero_le _)
    | step _ op' run' rest =>
      rw [op] at op'
      cases Option.some.inj op'
      rw [run] at run'
      cases Option.some.inj run'
      rw [Nat.add_assoc]
      exact .steps (.step op run (.refl _)) (ih rest cont)
    | hash _ op' _ _ _ =>
      rw [op] at op'
      exact absurd (Option.some.inj op') (ordinaryStep_ne_ecall run)

theorem LivePath.retarget_fixedSegment {im : Image} {h : Hash}
    {P Q : MachineState → Prop} {s u : MachineState} {n b o : Nat}
    (live : LivePath im h s u n) (hit : Q u)
    (run : FixedSegment im h P s b o) (ends : ∀ v, P v → v.pc = 0x1010) :
    FixedSegment im h Q s b o := by
  induction run generalizing n with
  | next hp =>
    cases live with
    | refl => exact .next hit
    | step go _ _ _ | hash go _ _ _ _ => exact absurd (ends _ hp) go
  | closed run => exact .closed run
  | steps st _ ih =>
    exact steps_retarget st live hit (fun _ tail => ih tail)
  | hash op mode valid _ ih =>
    cases live with
    | refl => exact (FixedSegment.next hit).weaken (Nat.zero_le _) (Nat.zero_le _)
    | step _ op' step _ =>
      rw [op] at op'
      exact absurd (Option.some.inj op').symm (ordinaryStep_ne_ecall step)
    | hash _ _ _ _ tail => exact .hash op mode valid (ih tail)
  | weaken _ hb ho ih => exact (ih live).weaken hb ho

#print axioms steps_retarget
#print axioms LivePath.retarget_fixedSegment
end Alias29.U2752.SignerLog.HT3Return
