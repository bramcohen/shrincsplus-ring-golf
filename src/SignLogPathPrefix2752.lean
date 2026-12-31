import SignLogPath2752
import SignLogChainAgreement2752

/-! See docs/reduction/SignLogPathPrefix2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan.Attached (Layer)
open TargetStages (stop successPC)
open TargetStages.Issue (Prefix ownerStop)
open Direct (inside)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def interior : Direct.Windows :=
  [(0x1d6c,41),(0x1f10,25),(0x2058,22),(0x3748,4),(0x3e08,33),
   (0x41ec,4),(0x491c,34),(0x69cc,99),(0x6b6c,39)]

theorem interior_valid : revealWindows.all (Direct.valid (Direct.checked interior)) := by
  decide +kernel

variable {s t u : MachineState} {h : Hash} {i : Instruction} {n c : ℕ} {l : Layer}

private theorem advance {dest : Direct.Windows}
    (valid : revealWindows.all (Direct.valid (Direct.checked dest)))
    (here : inside revealWindows s.pc) (op : fetch Signer.image s = some i)
    (step : ordinaryStep s i = some t) : fetch image s = some i ∧ inside dest t.pc := by
  obtain ⟨same,check⟩ := Direct.fetched valid here op
  refine ⟨same,?_⟩
  unfold Direct.checked at check
  split at check
  next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
  next =>
    cases typ : classify i with
    | none => simp [typ] at check
    | some m =>
      rw [typ] at check
      rw [classify_sound typ] at step
      exact Direct.move (m := m) check step

theorem avoid (a : inside interior s.pc) (l : Layer) : ¬ stop l s := by
  rintro (e|e|e) <;> rw [e] at a <;> cases l <;> exact absurd a (by decide)

theorem avoid_owner (a : inside interior s.pc) : ¬ ownerStop s := by
  rintro (e|e) <;> rw [e] at a <;> exact absurd a (by decide)

private theorem remain (here : inside revealWindows s.pc) (past : inside interior s.pc)
    (run : Steps Signer.image s n c t) : inside interior t.pc := by
  induction run with
  | refl => exact past
  | step op step _ ih =>
    exact ih (advance reveal_valid here op step).2 (advance interior_valid here op step).2

theorem reveal_prefix {cut : MachineState → Prop}
    (safe : ∀ v : MachineState, inside interior v.pc → ¬ cut v)
    (here : inside revealWindows s.pc) (go : ¬ cut s) (run : Steps Signer.image s n c t) :
    Prefix image h cut s t n := by
  induction run with
  | refl => exact Prefix.refl
  | @step s u t i n c op step _ ih =>
    obtain ⟨same,next⟩ := advance reveal_valid here op step
    rw [Nat.add_comm n 1]
    exact (Prefix.ordinary go same step).trans
      (ih next (safe u (advance interior_valid here op step).2))

theorem before_reveal (here : Inside s) (run : Steps Signer.image s n c t)
    (last : t.pc = successPC l) : Prefix image h (stop l) s t n := by
  induction run with
  | refl => exact Prefix.refl
  | @step s u t i n c op step rest ih =>
    rcases here with ⟨first,link⟩|rev
    · have go : ¬ stop l s := by
        rintro (e|e|e) <;> rw [e] at first <;> cases l <;> exact absurd first (by decide)
      obtain ⟨same,check⟩ := Direct.fetched validated first op
      rw [Nat.add_comm n 1]
      refine (Prefix.ordinary go same step).trans (ih ?_ last)
      unfold checked at check
      cases typ : classify i with
      | none => simp [typ] at check
      | some m =>
        rw [typ] at check
        rw [classify_sound typ] at step
        exact move (m := m) link check step
    · have past := remain (advance reveal_valid rev op step).2
        (advance interior_valid rev op step).2 rest
      exact absurd (Or.inl last) (avoid past l)

end Alias29.U2752.SignerLog.Scan.PathWindow
