import SignLogA5Canon2752

/-! Exact per-instruction criterion of SignLogA5Permit2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def Issues (C : MachineState → Prop) (u : MachineState) : Prop :=
  ¬ C u ∧ fetch image u = some (.base .ECALL) ∧ u.getReg .x5 = 0 ∧
    hashArgumentsValid u = true

variable {h : Hash} {C : MachineState → Prop} {a : Uniform2752.Reuse.Mask.Addr}
  {s t : MachineState} {e : ℕ}

theorem oneIff :
    Canon.Good image C h (ownerChecked a) s 1 ↔
      (Issues C s → ownerChecked a (hashInput s)) := by
  constructor
  · rintro ok ⟨go,op,mode,valid⟩
    apply ok
    rw [(Canon.hash_step (h := h) go op mode valid 0).1]
    exact List.mem_cons_self
  · intro allow
    rcases Canon.cases_of (im := image) (cut := C) s with
      stuck | ⟨go,op,mode,valid⟩ | ⟨i,t,go,op,step⟩
    · exact Canon.stuck_good stuck 1
    · exact Canon.hash_good go op mode valid (allow ⟨go,op,mode,valid⟩)
    · exact Canon.ordinary_good go op step

theorem canonAtIff :
    Canon.Good image C h (ownerChecked a) s e ↔
      ∀ i < e, Issues C (Canon.E image C h s i) →
        ownerChecked a (hashInput (Canon.E image C h s i)) := by
  constructor
  · intro ok i hi
    have eq : e = i + (1 + (e-i-1)) := by omega
    rw [eq] at ok
    have tail := (Canon.good_of_split (n := i) (k := 1+(e-i-1)) ok).2
    exact oneIff.mp (Canon.good_of_split (n := 1) (k := e-i-1) tail).1
  · induction e with
    | zero =>
      intro _ q mem
      change q ∈ ([] : List Query) at mem
      cases mem
    | succ n ih =>
      intro atStep
      exact Canon.good_split (n := n) (k := 1)
        (ih fun i hi => atStep i (Nat.lt_succ_of_lt hi))
        (oneIff.mpr (atStep n (Nat.lt_succ_self n)))

theorem goodAtIff (path : Prefix image h C s t e) :
    good h C a s t e ↔
      ∀ i < e, Issues C (Canon.E image C h s i) →
        ownerChecked a (hashInput (Canon.E image C h s i)) := by
  rw [goodIff,canonAtIff,and_iff_right path]

#print axioms oneIff
#print axioms canonAtIff
#print axioms goodAtIff
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
