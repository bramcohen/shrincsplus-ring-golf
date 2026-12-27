import Uniform2752QuietBound
import Uniform2752QuietModes
import Uniform2752QuietHistoryRow
import Uniform2752WitnessMass

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the single-slot rows of a valid witness at `j = 11`, in the form `support_group_le` takes.
Statement first. For `w : WitnessV2 k q 11` put `rowA w h = targetMass (kind 11 (status h))` on a `history` slot and `0` elsewhere,
`rowQ w h = tightEdge (kind 11 (status h)) / 2048` on a `history` slot, `5/9984` on a `quiet` slot and `1/2048` otherwise
(`status h = (w.2.1 h).toStatus`). `single_rows`: for `validWitnessV2 k q 11 s w` and a single slot `h ∈ singleSlots k w`,
`(S h).card ≤ slotMass k w h` and `Bounds c (distribution (routeOf k) (S h) (slotMass k w h) c) (rowA w h) (rowQ w h)` at the guard site
`c = (fromRoute (coreWord k w.1)).site 44`. By mode: `history_row` / `history_card`, `quiet_row` / `quietHistoryCard_eleven_proved`,
`pinned_row` / `pinned4Card`.
The hypotheses are jointly satisfiable (for example `q = 0`, where there are no slots). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section

def rowA (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) : ℚ :=
  if w.2.2.1 h = SlotModeV2.history then
    Paired.ChainHistory.targetMass (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus)
  else 0

def rowQ (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) : ℚ :=
  if w.2.2.1 h = SlotModeV2.history then
    ((Paired.ChainHistory.tightEdge (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus) : ℕ) : ℚ) / 2048
  else if w.2.2.1 h = SlotModeV2.quiet then 5 / 9984
  else 1 / 2048

theorem single_rows (k : Fin 3) {q : ℕ} {s : Mix.State} (w : WitnessV2 k q 11)
    (hw : validWitnessV2 k q 11 s w) (h : Fin q) (hh : h ∈ singleSlots k w) :
    ((w.2.2.2.1 h).card : ℚ) ≤ slotMass k w h ∧
      Bounds ((fromRoute (Reentry.coreWord k w.1)).site 44)
        (distribution (Reentry.routeOf k) (w.2.2.2.1 h) (slotMass k w h)
          ((fromRoute (Reentry.coreWord k w.1)).site 44)) (rowA k w h) (rowQ k w h) := by
  obtain ⟨hs, hsingle, hpair⟩ := hw
  have hh' : (∀ m, w.2.2.1 h ≠ SlotModeV2.pairFst m) ∧ (∀ m, w.2.2.1 h ≠ SlotModeV2.pairSnd m) :=
    (mem_filter.mp hh).2
  rcases hmd : w.2.2.1 h with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨m | m⟩⟩⟩
  · -- history
    obtain ⟨hne, hne2, hH⟩ := (hsingle h).1 hmd
    have e1 : slotMass k w h =
        (minHistoryMass k 11 (w.2.2.2.1 h) (w.2.1 h).toStatus : ℚ) := by
      simp [slotMass, hmd, SlotModeV2.history]
    have e2 : rowA k w h = Paired.ChainHistory.targetMass
        (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus) := by
      simp [rowA, hmd, SlotModeV2.history]
    have e3 : rowQ k w h = ((Paired.ChainHistory.tightEdge
        (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus) : ℕ) : ℚ) / 2048 := by
      simp [rowQ, hmd, SlotModeV2.history]
    rw [e1, e2, e3]
    exact ⟨history_card k w.1 _ _ _ hH,
      history_row k w.1 _ _ (OrdStatus.ordinary (w.2.1 h)) _ hH⟩
  · -- quiet
    obtain ⟨hg, hQ⟩ := (hsingle h).2.1 hmd
    have e1 : slotMass k w h = 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44 := by
      simp [slotMass, hmd, SlotModeV2.history, SlotModeV2.quiet]
    have e2 : rowA k w h = 0 := by
      simp [rowA, hmd, SlotModeV2.history, SlotModeV2.quiet]
    have e3 : rowQ k w h = 5 / 9984 := by
      simp [rowQ, hmd, SlotModeV2.history, SlotModeV2.quiet]
    rw [e1, e2, e3]
    refine ⟨?_, quiet_row k w.1 _ hQ⟩
    exact_mod_cast quietHistoryCard_eleven_proved k w.1 _ hQ
  · -- pinned4
    obtain ⟨_, hg, p, hP⟩ := (hsingle h).2.2 hmd
    have e1 : slotMass k w h = 2 ^ 40 := by
      simp [slotMass, hmd, SlotModeV2.history, SlotModeV2.quiet, SlotModeV2.pinned4]
    have e2 : rowA k w h = 0 := by
      simp [rowA, hmd, SlotModeV2.history, SlotModeV2.quiet, SlotModeV2.pinned4]
    have e3 : rowQ k w h = 1 / 2048 := by
      simp [rowQ, hmd, SlotModeV2.history, SlotModeV2.quiet, SlotModeV2.pinned4]
    rw [e1, e2, e3]
    refine ⟨?_, pinned_row k w.1 p _ hP⟩
    exact_mod_cast pinned4Card k w.1 11 _ hP.1
  · exact absurd hmd (hh'.1 m)
  · exact absurd hmd (hh'.2 m)

#print axioms single_rows
end
end Uniform2754.ChainDetailed.Product
