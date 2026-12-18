import Uniform2754ChainLateProofCensus
/-!
The census at date 0 (danieljperry-c1, the pilot cell of `CensusMass`).

`CensusMass` (HighEndpointProfileRow.lean:79) asks `census k hn hj p ≤ mass p` on `grid n`.  At
`j = 0` the census collapses, which is why this is the pilot cell:

* every recorded lane has `r a = 1` (`Population.valid` with `j = 0`), so the current window is all
  of `v.R` and the three back windows are empty (`windowZeroZero`, `windowZeroOne`);
* hence the snapshot's profile is `packed n w (if 0 < w then 1 else 0) 0` with `w = |C ∪ R|`
  (`profileZero`), so only `n + 1` of the `4 (n+1) 2` grid profiles are labelled at all;
* so `census` vanishes off them (`censusZeroOff`): at `j = 0` a profile that is not
  `zeroProfile n w` for some `w ≤ n` carries no mass — 30 of the 240 grid profiles at `n = 29`.

The same reading works at every date, which is the general part of this file: `profileHigh`,
`profileMidSmall`, `profileMid` (no mid flag off the quarter dates) and `profileMidEarly` (none
before date 12) give `censusOff`, so at every date with `j % 4 ≠ 0` — three dates in four, the
endpoint dates 25, 26, 27, 29, 30, 31, 33, 34 among them — half the grid carries nothing.  At
`j = 4` and `j = 8` the same holds by `profileMidEarly`.

What is left at `j = 0` is one inequality per `w`, the **entry distribution** of the block state in
`BLOCK_STATE.md`: `k` virtual companions are the `w` lanes of `C ∪ R`, with no follow-alongs yet.
`EntryBound` below states it, and `censusMassZero` turns it into `CensusMass` at `j = 0`.
`EntryBound` is the one probability input; everything else here is proved.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n : ℕ} {k : Fin 3} {x : Ticket}

theorem windowEmpty {j s t : ℕ} (v : Population k n j x) (h : t ≤ s) : window v s t = ∅ := by
  unfold window
  rw [filter_eq_empty_iff]
  intro i _
  rintro ⟨h1, h2⟩
  omega

theorem windowZeroZero (v : Population k n 0 x) : window v 0 0 = ∅ := windowEmpty v le_rfl

theorem windowZeroOne (v : Population k n 0 x) : window v 0 1 = v.R := by
  unfold window
  rw [filter_eq_self]
  intro i hi
  have h := v.valid i hi
  exact ⟨by omega, by omega⟩

theorem oddGapZero (v : Population k n 0 x) : oddGap v 0 0 = ∅ := by
  unfold oddGap
  rw [windowZeroZero]
  exact filter_empty _

/-- At date 0 the snapshot's profile only records `w = |C ∪ R|`. -/
theorem profileZero (v : Population k n 0 x) :
    (exactSnapshot v).profile =
      packed n (v.C ∪ v.R).card (if 0 < (v.C ∪ v.R).card then 1 else 0) 0 := by
  have hb : (0 : ℕ) - 0 % 4 = 0 := rfl
  have e1 : (window v (0 - 0 % 4) (0 + 1)) = v.R := windowZeroOne v
  have e2 : ∀ a b : ℕ, a = 0 → b = 0 → window v a b = ∅ := by
    intro a b ha hb; subst ha; subst hb; exact windowZeroZero v
  simp only [Snapshot.profile, exactSnapshot, hb, e1, Nat.zero_mod]
  simp only [e2 0 0 rfl, card_empty, oddGapZero v, inter_empty, add_zero, if_true,
    Nat.zero_lt_succ]

/-! ### Every date: the mid flag and the high field -/

variable {j : ℕ}

/-- Off the quarter dates the mid flag is never set. -/
theorem profileMid (v : Population k n j x) (h : j % 4 ≠ 0) :
    (exactSnapshot v).profile.mid = 0 := by
  simp only [Snapshot.profile, packed, h, if_false]
  exact Nat.min_zero _

/-- On any date the mid flag is at most one. -/
theorem profileMidSmall (v : Population k n j x) (hj : j < 44) :
    (exactSnapshot v).profile.mid ≤ 1 := by
  have hb : (exactSnapshot v).tz ≤ 1 :=
    bitsOf v (exactSnapshot v) (j - j % 4 - 12) (j - j % 4 - 8) (by omega) (by omega)
  simp only [Snapshot.profile, packed]
  refine (Nat.min_le_right _ _).trans ?_
  split_ifs with h
  · exact hb
  · exact Nat.zero_le _

/-- On any date the high field is at most three: the current flag and the two tag bits. -/
theorem profileHigh (v : Population k n j x) (hj : j < 44) :
    (exactSnapshot v).profile.high ≤ 3 := by
  have hx : (exactSnapshot v).tx ≤ 1 :=
    bitsOf v (exactSnapshot v) (j - j % 4 - 4) (j - j % 4) (by omega) (by omega)
  have hy : (exactSnapshot v).ty ≤ 1 :=
    bitsOf v (exactSnapshot v) (j - j % 4 - 8) (j - j % 4 - 4) (by omega) (by omega)
  simp only [Snapshot.profile, packed]
  refine (Nat.min_le_right _ _).trans ?_
  split_ifs <;> omega

/-- Before date 12 the mid flag is never set either: its window is empty. -/
theorem profileMidEarly (v : Population k n j x) (h : j < 12) :
    (exactSnapshot v).profile.mid = 0 := by
  have hz : (exactSnapshot v).tz = 0 := by
    have e : oddGap v (j - j % 4 - 12) (j - j % 4 - 8) = ∅ := by
      unfold oddGap
      rw [windowEmpty v (by omega)]
      exact filter_empty _
    simp only [exactSnapshot, e, inter_empty, card_empty]
  simp only [Snapshot.profile, packed, hz]
  split_ifs <;> exact Nat.min_zero _

/-- A profile the census of date `j` can label at all. -/
def Labelled (n j : ℕ) (p : Profile) : Prop :=
  p.high ≤ 3 ∧ p.mid ≤ 1 ∧ (j % 4 ≠ 0 ∨ j < 12 → p.mid = 0)

theorem labelled_of_profile (v : Population k n j x) (hj : j < 44) :
    Labelled n j ((exactSnapshot v).profile) :=
  ⟨profileHigh v hj, profileMidSmall v hj, fun h => h.elim (profileMid v) (profileMidEarly v)⟩

/-- **The census vanishes off the labelled profiles**, at every date. -/
theorem censusOff (hn : 0 < n) (hj : j < 44) (p : Profile) (h : ¬ Labelled n j p) :
    census k hn hj p = 0 := by
  unfold census
  have empty : ∀ y : Ticket,
      ((regions k hn hj y).filter (fun H => regionLabel k hn hj y H = p)) = ∅ := by
    intro y
    rw [filter_eq_empty_iff]
    intro H _ he
    exact h (he ▸ labelled_of_profile (representative k hn hj y H) hj)
  simp only [empty, sum_empty]
  simp [avg]

#print axioms censusOff

/-- The profiles date 0 can label, one per `w = |C ∪ R| ≤ n`. -/
def zeroProfile (n w : ℕ) : Profile := packed n w (if 0 < w then 1 else 0) 0

theorem profileZero' (v : Population k n 0 x) :
    (exactSnapshot v).profile = zeroProfile n (v.C ∪ v.R).card := profileZero v

theorem zeroCard (v : Population k n 0 x) : (v.C ∪ v.R).card ≤ n := by
  simpa using card_le_univ (v.C ∪ v.R)

/-- At date 0 the census is carried by the `n + 1` profiles of `zeroProfile`. -/
theorem censusZeroOff (hn : 0 < n) (hj : (0:ℕ) < 44) (p : Profile)
    (h : ∀ w ≤ n, p ≠ zeroProfile n w) : census (j := 0) k hn hj p = 0 := by
  unfold census
  have empty : ∀ y : Ticket,
      ((regions k hn hj y).filter (fun H => regionLabel k hn hj y H = p)) = ∅ := by
    intro y
    rw [filter_eq_empty_iff]
    intro H _ he
    have e : regionLabel k hn hj y H
        = zeroProfile n ((representative k hn hj y H).C ∪ (representative k hn hj y H).R).card :=
      profileZero' _
    exact h _ (zeroCard _) (he ▸ e)
  simp only [empty, sum_empty]
  simp [avg]

/-- **The entry distribution** (named, the one probability input at date 0).  For each `w`, the
weighted mass of the regions whose block starts with `w` companions and no follow-alongs. -/
def EntryBound (k : Fin 3) (n : ℕ) (hn : 0 < n) (mass : Profile → ℚ) : Prop :=
  ∀ w ≤ n, census (j := 0) k hn (by omega) (zeroProfile n w) ≤ mass (zeroProfile n w)

/-- `CensusMass` at date 0 from the entry distribution alone. -/
theorem censusMassZero (hn : 0 < n) (mass : Profile → ℚ) (hm : ∀ p, 0 ≤ mass p)
    (entry : EntryBound k n hn mass) :
    ∀ p ∈ grid n, census (j := 0) k hn (by omega) p ≤ mass p := by
  intro p _
  by_cases hc : ∃ w ≤ n, p = zeroProfile n w
  · obtain ⟨w, hw, rfl⟩ := hc
    exact entry w hw
  · simp only [not_exists] at hc
    replace hc : ∀ w ≤ n, p ≠ zeroProfile n w := fun w hw e => hc w ⟨hw, e⟩
    rw [censusZeroOff hn (by omega) p hc]
    exact hm p

#print axioms profileZero
#print axioms censusZeroOff
#print axioms censusMassZero

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
