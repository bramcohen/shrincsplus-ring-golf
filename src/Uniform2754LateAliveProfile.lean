import Uniform2754ChainLateProofGrid
/-!
The census label does not depend on the kept lanes (danieljperry-c1, survival route, step D).

`exactSnapshot` (`Uniform2754ChainLateProofGrid.lean`) chooses `keep` with `Classical.choose` of
`premiumSelection`, and its tag counts `tx, ty, tz` are `|keep ∩ oddGap|` over three windows.
Every one of those windows is a single four-date block (or empty), `keep` holds exactly one
extra release per block that has one, so each tag count is just "does this block contain an
extra release".  Hence the profile is a function of `C, R, r, d` alone:

* `win`, `odd`, `bit` are the window, the odd-gap filter and its indicator on bare release data;
* `profileOf C R r d j` is the snapshot profile written with `bit` in place of the tag counts;
* `tagBit`: for any `keep` with the three properties `premiumSelection` gives, the count over a
  block window is the indicator, whichever `keep` was chosen;
* `profile_eq`: `(exactSnapshot v).profile = profileOf v.C v.R v.r v.d j`.

This is what lets a record that is not a `Population` (an alive bucket, whose last date may be
`Direct`, so `Population.unique` can fail) carry the same label as the census uses.

Complete proof.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Alive

/-- Releases dated in `(s, t]`, on bare release data. -/
def win (R : Finset (Fin n)) (r : Fin n → ℕ) (s t : ℕ) := R.filter fun i => s < r i ∧ r i ≤ t

/-- The odd-gap releases of a window. -/
def odd (R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (s t : ℕ) :=
  (win R r s t).filter fun i => (d i).natAbs ≠ 1

/-- Does the window hold an odd-gap release. -/
def bit (R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (s t : ℕ) : ℕ :=
  if (odd R r d s t).Nonempty then 1 else 0

/-- The census label, from release data alone. -/
def profileOf (n : ℕ) (C R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (j : ℕ) : Profile :=
  let b := j - j % 4
  let w := (C ∪ win R r b (j + 1)).card
  packed n (w + (win R r (b - 4) b).card + (win R r (b - 8) (b - 4)).card +
      if j % 4 < 2 then (win R r (b - 12) (b - 8)).card else 0)
    ((if w > 0 then 1 else 0) + bit R r d (b - 4) b + bit R r d (b - 8) (b - 4))
    (if j % 4 = 0 then bit R r d (b - 12) (b - 8) else 0)

variable (v : Population k n j x)

theorem window_eq (s t : ℕ) : window v s t = win v.R v.r s t := rfl
theorem oddGap_eq (s t : ℕ) : oddGap v s t = odd v.R v.r v.d s t := rfl

/-- **Choice-independence of a tag count.**  On a window that is one four-date block, or empty,
the kept extras it contains number exactly one if it holds any extra release, else none. -/
theorem tagBit (keep : Finset (Fin n)) (sub : keep ⊆ extras v)
    (inj : Set.InjOn (blockId v) (↑keep))
    (cover : ∀ i ∈ extras v, ∃ a ∈ keep, blockId v a = blockId v i)
    (s t : ℕ) (hs : s % 4 = 0) (shape : t = s + 4 ∨ t ≤ s) :
    (keep ∩ oddGap v s t).card = bit v.R v.r v.d s t := by
  rcases shape with ht | ht
  · subst ht
    unfold bit
    split_ifs with ne
    · apply le_antisymm
      · rw [card_le_one]
        intro i hi a ha
        simp only [mem_inter, oddGap, window, mem_filter] at hi ha
        apply inj hi.1 ha.1
        unfold blockId
        omega
      · obtain ⟨i, hi⟩ := ne
        have hi' := hi
        simp only [odd, win, mem_filter] at hi'
        have hx : i ∈ extras v := mem_filter.mpr ⟨hi'.1.1, hi'.2⟩
        obtain ⟨a, ha, e⟩ := cover i hx
        have ax := mem_filter.mp (sub ha)
        have va := v.valid a ax.1
        have vi := v.valid i hi'.1.1
        unfold blockId at e
        have m : a ∈ keep ∩ oddGap v s (s + 4) := by
          simp only [mem_inter, oddGap, window, mem_filter]
          exact ⟨ha, ⟨ax.1, by omega, by omega⟩, ax.2⟩
        exact card_pos.mpr ⟨a, m⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro i hi
      apply ne
      exact ⟨i, (mem_inter.mp hi).2⟩
  · have e : oddGap v s t = ∅ := by
      unfold oddGap window
      rw [filter_filter, filter_eq_empty_iff]
      intro i _ h
      omega
    have e' : odd v.R v.r v.d s t = ∅ := e
    simp [e, bit, e']

/-- **The census label is the release-data label.** -/
theorem profile_eq : (exactSnapshot v).profile = profileOf n v.C v.R v.r v.d j := by
  obtain ⟨sub, inj, cov⟩ := (premiumSelection v).choose_spec
  have cover : ∀ i ∈ extras v, ∃ a ∈ (premiumSelection v).choose, blockId v a = blockId v i :=
    fun i hi => (cov i hi).imp fun a h => ⟨h.1, h.2.1⟩
  have hb : (j - j % 4) % 4 = 0 := by omega
  have sh (c : ℕ) : j - j % 4 - 4 * c = j - j % 4 - 4 * c - 4 + 4 ∨
      j - j % 4 - 4 * c ≤ j - j % 4 - 4 * c - 4 := by omega
  have tx := tagBit v _ sub inj cover (j - j % 4 - 4) (j - j % 4) (by omega) (by omega)
  have ty := tagBit v _ sub inj cover (j - j % 4 - 8) (j - j % 4 - 4) (by omega) (by omega)
  have tz := tagBit v _ sub inj cover (j - j % 4 - 12) (j - j % 4 - 8) (by omega) (by omega)
  simp only [Snapshot.profile, exactSnapshot, profileOf, window_eq, tx, ty, tz]

#print axioms tagBit
#print axioms profile_eq

end Alive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
