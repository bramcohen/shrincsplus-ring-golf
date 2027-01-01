import SignLogCapMenuRun2752
import SignLogCapWalkLeg2752

/-! Transport linear windows with the existing instruction checks,
retaining the cycle count. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LogCap.OwnerWalk (Leg)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {a n c : Nat}

private theorem linear_pc {m : Micro} (ok : linear m) (step : m.exec s = some t) :
    t.pc = s.pc + 4 := by
  cases m <;> simp only [linear] at ok <;> try contradiction
  · simp only [Micro.exec,Option.some.injEq] at step
    subst t
    rfl
  · simp only [Micro.exec] at step
    split at step <;> cases step <;> rfl
  · simp only [Micro.exec] at step
    split at step <;> cases step <;> rfl

theorem Checked.transfer {len : Nat} (check : Checked a len)
    (run : Steps Signer.image s n c t) (low : a ≤ s.pc.toNat)
    (high : s.pc.toNat+4*n ≤ a+4*len) : Steps image s n c t := by
  have four : (4 : Word).toNat = 4 := rfl
  obtain ⟨_,hi,cert⟩ := check
  induction run with
  | refl => exact .refl _
  | @step s u t i k d op step tail ih =>
    have here : Direct.inside [(a,len)] s.pc := by
      simp only [Direct.inside,List.any_cons,List.any_nil,Bool.or_false,decide_eq_true_eq]
      omega
    obtain ⟨same,ok⟩ := Direct.fetched cert here op
    refine .step same step ?_
    by_cases z : k = 0
    · subst k
      cases tail
      exact .refl _
    have inside : s.pc.toNat+4 < a+4*len := by omega
    simp only [test,decide_eq_true_eq,Bool.or_eq_true,not_le.mpr inside,false_or] at ok
    cases typ : classify i with
    | none => simp [typ] at ok
    | some m =>
      rw [classify_sound typ] at step
      have e := linear_pc (m := m) (by simpa [typ] using ok) step
      have val : u.pc.toNat = s.pc.toNat+4 := by
        rw [e,BitVec.toNat_add_of_lt (by omega)]
        rfl
      exact ih (by omega) (by omega)

theorem Checked.charge {len : Nat} (check : Checked a len) (q : Hash)
    (run : Steps Signer.image s n c t) (low : a ≤ s.pc.toNat)
    (high : s.pc.toNat+4*n ≤ a+4*len) : Leg q s t 0 c :=
  Leg.steps q (check.transfer run low high)

theorem Checked.issue (check : Checked a 1) (q : Hash) (pc : s.pc.toNat = a)
    (op : fetch Signer.image s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) (one : (hashInput s).blocks = 1) :
    Leg q s (writeHash s (q (hashInput s))) 1 0 := by
  have here : Direct.inside [(a,1)] s.pc := by simp [Direct.inside,pc]
  exact Leg.request q (Direct.fetched check.2.2 here op).1 mode valid one

#print axioms Checked.transfer
#print axioms Checked.charge
#print axioms Checked.issue
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Menu
