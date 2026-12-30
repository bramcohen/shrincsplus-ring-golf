import SignLogPackPrefix2752
import SignLogRevealWindow2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Transport to the installed image". -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def linear : Micro → Bool
  | .alu .. | .load .. | .store .. => true
  | _ => false

def test (endPC : Nat) (p : Word) (i : Instruction) :=
  decide (endPC ≤ p.toNat + 4) || (classify i).any linear

def Checked (a n : Nat) : Prop :=
  0x136c < a ∧ a+4*n ≤ 0x8ce8 ∧ [(a,n)].all (Direct.valid (test (a+4*n))) = true

variable {s t : MachineState} {a n c : Nat} {i : Instruction}

private theorem next {m : Micro} (ok : linear m) (step : m.exec s = some t) :
    t.pc = s.pc + 4 := by
  cases m <;> simp only [linear] at ok <;> try contradiction
  · simp only [Micro.exec,Option.some.injEq] at step
    subst t
    rfl
  · simp only [Micro.exec] at step
    split at step
    · cases step; rfl
    · contradiction
  · simp only [Micro.exec] at step
    split at step
    · cases step; rfl
    · contradiction

private theorem follows {e : Nat} (ok : test e s.pc i) (inside : s.pc.toNat+4 < e)
    (step : ordinaryStep s i = some t) : t.pc = s.pc+4 := by
  simp only [test,decide_eq_true_eq,Bool.or_eq_true,not_le.mpr inside,false_or] at ok
  cases typ : classify i with
  | none => simp [typ] at ok
  | some m =>
    rw [classify_sound typ] at step
    exact next (by simpa [typ] using ok) step

theorem Checked.run {len : Nat} (check : Checked a len) (h : Hash)
    (run : Steps Signer.image s n c t) (low : a ≤ s.pc.toNat)
    (high : s.pc.toNat+4*n ≤ a+4*len) :
    Prefix image h ownerStop s t n := by
  have far : (0x8ce8 : Word).toNat = 0x8ce8 := rfl
  have near : (0x136c : Word).toNat = 0x136c := rfl
  have four : (4 : Word).toNat = 4 := rfl
  obtain ⟨lo,hi,cert⟩ := check
  induction run with
  | refl => exact Prefix.refl
  | @step s u t i k d op step tail ih =>
    have here : Direct.inside [(a,len)] s.pc := by
      simp only [Direct.inside,List.any_cons,List.any_nil,Bool.or_false,decide_eq_true_eq]
      omega
    obtain ⟨same,ok⟩ := Direct.fetched cert here op
    have avoid : ¬ ownerStop s := by
      rintro (eq|eq) <;> rw [eq] at low high <;> omega
    rw [Nat.add_comm k 1]
    apply (Prefix.ordinary avoid same step).trans
    by_cases z : k = 0
    · subst k
      cases tail
      exact Prefix.refl
    · have e := follows ok (by omega) step
      have val : u.pc.toNat = s.pc.toNat+4 := by
        rw [e,BitVec.toNat_add_of_lt (by omega)]
        rfl
      exact ih (by omega) (by omega)

theorem Checked.hash (check : Checked a 1) (h : Hash) (pc : s.pc.toNat = a)
    (op : fetch Signer.image s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) :
    Prefix image h ownerStop s (writeHash s (h (hashInput s))) 1 := by
  have far : (0x8ce8 : Word).toNat = 0x8ce8 := rfl
  have near : (0x136c : Word).toNat = 0x136c := rfl
  have four : (4 : Word).toNat = 4 := rfl
  obtain ⟨lo,hi,cert⟩ := check
  have here : Direct.inside [(a,1)] s.pc := by simp [Direct.inside,pc]
  have avoid : ¬ ownerStop s := by
    rintro (eq|eq) <;> rw [eq] at pc <;> omega
  exact Prefix.hash avoid (Direct.fetched cert here op).1 mode valid

end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Menu
