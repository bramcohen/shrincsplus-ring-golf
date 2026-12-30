import SignLogExitLink2752
import Uniform2752KeygenLaunch

/-! The step count returned by the stopped interpreter suffices for exit transfer. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil hashCost stepCost)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem stopped_link (im : Image) (h : Hash) (stop : MachineState → Prop) :
    ∀ (k : ℕ) (s : MachineState),
      let e := evalWithAnswerFn h (selfRunUntil im stop k s)
      ExitLink im h s e.1 e.2.steps := by
  intro k
  induction k with
  | zero => intro s; exact ExitLink.refl
  | succ k ih =>
    intro s e
    unfold e
    unfold selfRunUntil
    split
    · exact ExitLink.refl
    split
    · exact ExitLink.refl
    next hf =>
      split
      next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [evalWithAnswerFn_bind,evalWithAnswerFn_map,evalWithAnswerFn_hQuery]
        exact (ExitLink.hash (h := h) hf hc.1 hc.2).trans (ih _)
      · exact ExitLink.refl
    next i _ hf =>
      split
      · exact ExitLink.refl
      next t ht =>
        simp only [evalWithAnswerFn_map]
        have run : Steps im s 1 (instructionCycles i) t := .step hf ht (.refl t)
        exact (ExitLink.steps run).trans (ih t)

#print axioms stopped_link
end Alias29.U2752.SignerLog.Scan
