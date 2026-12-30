import SignLogCapMenuCode2752
import SignLogSlice2752
import SignLogUntilPrefix2752

/-! An exact menu run on the code-only slice of the menu words is a stopped-interpreter
prefix on the capped signer log, for any stop predicate that never holds inside the menu. -/

namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TargetStages.Issue (Prefix)
set_option autoImplicit false

/-- The menu words alone, at 0x6da8. -/
abbrev menuSlice : Image := slice 0x6da8 Signer.menuWords

set_option maxRecDepth 20000 in
instance sliceMenu : Signer.MenuCode menuSlice :=
  ⟨slice_at (by decide) (by decide) (by rw [Signer.menuWords_length]; decide)⟩

variable {p : Word} {xs : List (BitVec 32)} {s t : MachineState} {b : Nat}
    {cut : MachineState → Prop}

private theorem quiet_prefix (h : Hash) (q : Quiet image cut s t b) : Prefix image h cut s t b := by
  induction q with
  | refl => exact .refl
  | @step s u t n i go op step _ ih =>
    rw [Nat.add_comm n 1]
    exact (Prefix.ordinary (h := h) go op step).trans ih

theorem run_lift (atCode : CodeAt image p xs)
    (clear : ∀ u : MachineState, p.toNat ≤ u.pc.toNat → u.pc.toNat < p.toNat + 4 * xs.length → ¬ cut u)
    (h : Hash) (run : Signer.MenuRun (slice p xs) h s t b) : ∃ k, Prefix image h cut s t k := by
  induction run with
  | refl => exact ⟨0, .refl⟩
  | steps run _ ih =>
    obtain ⟨_, quiet⟩ := slice_run atCode clear run
    obtain ⟨k, rest⟩ := ih
    exact ⟨_, (quiet_prefix h quiet).trans rest⟩
  | hash op mode valid _ ih =>
    obtain ⟨same, lo, hi⟩ := slice_fetch atCode op
    obtain ⟨k, rest⟩ := ih
    exact ⟨_, (Prefix.hash (clear _ lo hi) same mode valid).trans rest⟩
  | weaken _ _ ih => exact ih

/-- The menu, run on its own words, as a prefix of the capped signer log. -/
theorem menu_lift
    (clear : ∀ u : MachineState, 0x6da8 ≤ u.pc.toNat → u.pc.toNat < 0x71a0 → ¬ cut u)
    (h : Hash) (run : Signer.MenuRun menuSlice h s t b) : ∃ k, Prefix image h cut s t k :=
  run_lift logMenu.code (fun u lo hi => clear u lo (by rw [Signer.menuWords_length] at hi; exact hi)) h run

#print axioms run_lift
#print axioms menu_lift

end Alias29.U2752.SignerLog.Scan.PathWindow
