import SignLogCapMomentStageBounds2752
import SignLogCapMomentClosing2752
import SignLogCapMomentSkipClock2752

/-! Shared failure continuation values. See docs/reduction/SharedReplayContinuation2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (nextValAt quotes15 valAt)
open Classical
noncomputable section
set_option autoImplicit false

namespace Cuts

private theorem succ_level_choice {M : Type} {R : ℕ → ℕ → M → Prop} {U : ℕ → Prop}
    {S : ℕ → M} {L i n m j k : ℕ}
    (before : cutAt R U S L i = some (n, j))
    (after : cutAt R U S L (i + 1) = some (m, k)) :
    k = j ∨ k = j + 1 := by
  unfold cutAt at after
  rw [before] at after
  simp only at after
  split at after
  · have count := congrArg Prod.snd (Option.some.inj after)
    split at count
    · exact Or.inl count.symm
    · exact Or.inr count.symm
  · cases after

end Cuts

variable {D : Finset Query} (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)

private theorem live_succ_level_choice {i : ℕ} {j k : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j)
    (next : liveAt sub sk tree mark (i + 1) x = some k) :
    k = j ∨ k.val = j.val + 1 := by
  rcases Cuts.succ_level_choice (cutAt_of_live sk tree mark live)
      (cutAt_of_live sk tree mark next) with eq | eq
  · exact Or.inl (Fin.ext eq)
  · exact Or.inr eq

private theorem current_value_le_nextVal (j : Level) (more : j.val + 1 < 15) :
    sheet15Flow.value j ≤ (nextValAt quotes15 j : ℝ) := by
  have rat : ∀ k : Level, k.val + 1 < 15 → valAt quotes15 k ≤ nextValAt quotes15 k := by
    decide +kernel
  change (valAt quotes15 j : ℝ) ≤ (nextValAt quotes15 j : ℝ)
  exact_mod_cast rat j more

/-- The continuation value fits at every nonfinal level. At the final level it
suffices to exclude a successor at the unchanged level. -/
theorem shared_successor_value_le {i : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j)
    (last : j.val = 14 → liveAt sub sk tree mark (i + 1) x ≠ some j) :
    (liveAt sub sk tree mark (i + 1) x).elim 1 sheet15Flow.value ≤
      (nextValAt quotes15 j : ℝ) := by
  cases next : liveAt sub sk tree mark (i + 1) x with
  | none => exact nextVal_ge_one j
  | some k =>
    rcases live_succ_level_choice sk tree mark live next with eq | eq
    · subst k
      have more : j.val + 1 < 15 := by
        by_contra h
        exact last (by have := j.isLt; omega) next
      exact current_value_le_nextVal j more
    · have more : j.val + 1 < 15 := by rw [← eq]; exact k.isLt
      have same : k = (⟨j.val + 1, more⟩ : Level) := Fin.ext eq
      change sheet15Flow.value k ≤ (nextValAt quotes15 j : ℝ)
      rw [nextVal_eq_val_succ j more, ← same] <;> exact le_rfl

/-- A final-level successor at the unchanged level is impossible after fuel,
exit, or rejection, if no such Ready state occurred earlier in the stage. -/
theorem shared_successor_value_le_at_stop {i t : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j)
    (quiet : ∀ r, cutTime sub sk (readyOf sub sk tree mark) i x < r → r < t →
      r < CYCLE_LIMIT → runOpen sub sk x r →
      ¬ readyOf sub sk tree mark x (i + 1) j.val (runState sub sk x r))
    (stop : CYCLE_LIMIT ≤ t ∨ ¬ runOpen sub sk x t ∨ (runState sub sk x t).pc = 0x136c) :
    (liveAt sub sk tree mark (i + 1) x).elim 1 sheet15Flow.value ≤
      (nextValAt quotes15 j : ℝ) := by
  apply shared_successor_value_le sk tree mark live
  intro _ same
  have old := cutAt_of_live sk tree mark live
  have next := cutAt_of_live sk tree mark same
  have later := Cuts.cutAt_succ old next
  obtain ⟨within, op, rd⟩ := Cuts.cutAt_spec next
  let r := cutTime sub sk (readyOf sub sk tree mark) (i + 1) x
  have reached : t ≤ r := by
    by_contra h
    exact quiet r later (Nat.lt_of_not_ge h) within op rd
  rcases stop with fuel | closed | pc
  · exact (Nat.not_le_of_lt within) (fuel.trans reached)
  · exact closed (runOpen_down sk reached op)
  · have atT := runOpen_down sk reached op
    have before := runBlocks_eq_at_reject sk x atT pc reached
    have after := runBlocks_eq_at_reject sk x atT pc (reached.trans (Nat.le_add_right r 13))
    have charged := (ready_clock sk tree mark op rd).2
    change runBlocks sub sk x r = _ at before
    change runBlocks sub sk x (r + 13) = _ at after
    change runBlocks sub sk x (r + 13) = runBlocks sub sk x r + 1 at charged
    omega

#print axioms shared_successor_value_le
#print axioms shared_successor_value_le_at_stop

end
end Alias29.U2752.LogCap.Price
