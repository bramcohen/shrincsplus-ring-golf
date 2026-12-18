import Uniform2754HighEndpointCensusZero
/-!
`CensusMass` at every date, against the sharp support (danieljperry-c1, CH38 item (c)).

`CensusMass` asks `census k hn hj p ≤ mass p` on `grid n`.  `censusOff`
(`Uniform2754HighEndpointCensusZero.lean`) already shows the census vanishes off `Labelled`.  This
file sharpens the support and states the per-date reduction once, for every date:

* `packed_shape`: every packed profile has `recent ≤ n`, `high ≤ recent`, `mid + high ≤ recent`.
* `profileHighEarly`: the high field counts at most `1 + [b ≥ 4] + [b ≥ 8]` with `b = j - j % 4`,
  since the tag windows of the first two blocks are empty.
* `profileFirstBlock`: in the first block (`j < 4`) the high field is `[recent > 0]` exactly, which
  is the `j = 0` shape of `profileZero` carried to dates 1, 2, 3.
* `LabelledAt n j` collects all of this; `censusOffAt` shows the census vanishes off it.
* `censusMassAt` is the per-date reduction: `CensusMass` at date `j` from one named inequality per
  profile in the support, and nothing off it.

`supportAt` counts the support, so the sheet can see how many named per-profile inputs each date
carries.  At `n = 28`, against 232 grid profiles (116 under `Labelled` off the quarter dates, 232
on them): 29 at dates 0..3, 84 at 4..7, 110 at 8..11 and at every later date off the quarter, and
216 on the quarter dates from 12 on (`support28`, checked by `decide +kernel`).

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

/-- Every packed profile is well shaped. -/
theorem packed_shape (n a b c : ℕ) :
    (packed n a b c).recent ≤ n ∧ (packed n a b c).high ≤ (packed n a b c).recent ∧
      (packed n a b c).mid + (packed n a b c).high ≤ (packed n a b c).recent := by
  simp only [packed]
  omega

/-- The tag bits of the first two blocks are absent: `tx = 0` before date 4, `ty = 0` before 8. -/
theorem tagEarly (v : Population k n j x) :
    (j - j % 4 < 4 → (exactSnapshot v).tx = 0) ∧ (j - j % 4 < 8 → (exactSnapshot v).ty = 0) := by
  constructor
  · intro h
    have e : oddGap v (j - j % 4 - 4) (j - j % 4) = ∅ := by
      unfold oddGap
      rw [windowEmpty v (by omega)]
      exact filter_empty _
    simp only [exactSnapshot, e, inter_empty, card_empty]
  · intro h
    have e : oddGap v (j - j % 4 - 8) (j - j % 4 - 4) = ∅ := by
      unfold oddGap
      rw [windowEmpty v (by omega)]
      exact filter_empty _
    simp only [exactSnapshot, e, inter_empty, card_empty]

/-- The high field grows by at most one per completed block, up to three. -/
theorem profileHighEarly (v : Population k n j x) (hj : j < 44) :
    (exactSnapshot v).profile.high ≤
      1 + (if 4 ≤ j - j % 4 then 1 else 0) + (if 8 ≤ j - j % 4 then 1 else 0) := by
  have hx : (exactSnapshot v).tx ≤ 1 :=
    bitsOf v (exactSnapshot v) (j - j % 4 - 4) (j - j % 4) (by omega) (by omega)
  have hy : (exactSnapshot v).ty ≤ 1 :=
    bitsOf v (exactSnapshot v) (j - j % 4 - 8) (j - j % 4 - 4) (by omega) (by omega)
  have ⟨ex, ey⟩ := tagEarly v
  simp only [Snapshot.profile, packed]
  refine (Nat.min_le_right _ _).trans ?_
  by_cases h4 : 4 ≤ j - j % 4
  · by_cases h8 : 8 ≤ j - j % 4
    · simp only [h4, h8, if_true]; split_ifs <;> omega
    · have := ey (by omega)
      simp only [h4, h8, if_true, if_false]; split_ifs <;> omega
  · have := ex (by omega)
    have := ey (by omega)
    simp only [h4, if_false]
    split_ifs <;> omega

/-- In the first block the high field is exactly the current flag. -/
theorem profileFirstBlock (hn : 0 < n) (v : Population k n j x) (h : j < 4) :
    (exactSnapshot v).profile.high = if 0 < (exactSnapshot v).profile.recent then 1 else 0 := by
  have hb : j - j % 4 = 0 := by omega
  have ⟨ex, ey⟩ := tagEarly v
  have tx := ex (by omega)
  have ty := ey (by omega)
  have eX : (exactSnapshot v).X = 0 := by
    simp only [exactSnapshot, hb, Nat.zero_sub, windowEmpty v (le_refl 0), card_empty]
  have eY : (exactSnapshot v).Y = 0 := by
    simp only [exactSnapshot, hb, Nat.zero_sub, windowEmpty v (le_refl 0), card_empty]
  have eZ : (exactSnapshot v).Z = 0 := by
    simp only [exactSnapshot, hb, Nat.zero_sub, windowEmpty v (le_refl 0), card_empty]
  simp only [Snapshot.profile, packed, eX, eY, eZ, tx, ty]
  split_ifs <;> omega

/-- The sharp support of the census at date `j`. -/
def LabelledAt (n j : ℕ) (p : Profile) : Prop :=
  Labelled n j p ∧ p.recent ≤ n ∧ p.high ≤ p.recent ∧ p.mid + p.high ≤ p.recent ∧
    p.high ≤ 1 + (if 4 ≤ j - j % 4 then 1 else 0) + (if 8 ≤ j - j % 4 then 1 else 0) ∧
    (j < 4 → p.high = if 0 < p.recent then 1 else 0)

instance (n j : ℕ) (p : Profile) : Decidable (LabelledAt n j p) := by
  unfold LabelledAt Labelled; infer_instance

theorem labelledAt_of_profile (hn : 0 < n) (v : Population k n j x) (hj : j < 44) :
    LabelledAt n j ((exactSnapshot v).profile) := by
  have s := packed_shape n ((exactSnapshot v).w + (exactSnapshot v).X + (exactSnapshot v).Y +
    if j % 4 < 2 then (exactSnapshot v).Z else 0)
    ((if (exactSnapshot v).w > 0 then 1 else 0) + (exactSnapshot v).tx + (exactSnapshot v).ty)
    (if j % 4 = 0 then (exactSnapshot v).tz else 0)
  exact ⟨labelled_of_profile v hj, s.1, s.2.1, s.2.2, profileHighEarly v hj,
    profileFirstBlock hn v⟩

/-- **The census vanishes off the sharp support**, at every date. -/
theorem censusOffAt (hn : 0 < n) (hj : j < 44) (p : Profile) (h : ¬ LabelledAt n j p) :
    census k hn hj p = 0 := by
  unfold census
  have empty : ∀ y : Ticket,
      ((regions k hn hj y).filter (fun H => regionLabel k hn hj y H = p)) = ∅ := by
    intro y
    rw [filter_eq_empty_iff]
    intro H _ he
    exact h (he ▸ labelledAt_of_profile hn (representative k hn hj y H) hj)
  simp only [empty, sum_empty]
  simp [avg]

/-- **`CensusMass` at date `j`** from one named inequality per profile of the support. -/
theorem censusMassAt (hn : 0 < n) (hj : j < 44) (mass : Profile → ℚ) (hm : ∀ p, 0 ≤ mass p)
    (input : ∀ p ∈ grid n, LabelledAt n j p → census k hn hj p ≤ mass p) :
    ∀ p ∈ grid n, census k hn hj p ≤ mass p := by
  intro p hp
  by_cases h : LabelledAt n j p
  · exact input p hp h
  · rw [censusOffAt hn hj p h]
    exact hm p

/-- How many named per-profile inputs date `j` carries. -/
def supportAt (n j : ℕ) : ℕ := ((grid n).filter (LabelledAt n j)).card

theorem support28 : supportAt 28 0 = 29 ∧ supportAt 28 4 = 84 ∧ supportAt 28 8 = 110 ∧
    supportAt 28 13 = 110 ∧ supportAt 28 32 = 216 := by
  decide +kernel

#print axioms labelledAt_of_profile
#print axioms censusOffAt
#print axioms censusMassAt

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
