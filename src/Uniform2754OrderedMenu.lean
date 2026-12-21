import Mathlib.Order.Basic
import Mathlib.Tactic.NormNum
/-!
UNTESTED (not built by the author).

Piece (2) of the ordered branch of the end review (`docs/Uniform2754ChainRepairPhysicalEndReview.md`,
"Ordered branch"): which cells the ordered branch may price, as a decidable predicate.

From the text: at review dates `t = 27..32` the branch is used through size ten at loads through 53
("The code uses this branch through size ten at loads through 53"; larger sizes and loads above 53 use the
projected first-marker bound); at `t = 33` ordered sizes go through eight, and at `t = 34..36` through six.
Sizes start at 3.  The Lean date is `j = t - 1`.

`orderedMenu t m q` says the ordered branch may price size `m` at load `q` and review date `t` (loads are
bounded by 53 through date 32 and by the endpoint maximum 77 later).  The
complement on the cells the review prices at all is the set where the projected bound must be used.

Consumer: the ordered half of `Link.OrderedSound` (pieces (1) `OrderedAssign` fees and (3) the rolling
table follow); nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedMenu

/-- The largest size the ordered branch prices at review date `t`. -/
def maxSize (t : ℕ) : ℕ := if t ≤ 32 then 10 else if t = 33 then 8 else 6

/-- The largest load the ordered branch prices at review date `t` (only stated for `t <= 32`). -/
def maxLoad (t : ℕ) : ℕ := if t ≤ 32 then 53 else 77

/-- The ordered branch may price size `m` at load `q` and review date `t`. -/
def orderedMenu (t m q : ℕ) : Prop :=
  27 ≤ t ∧ t ≤ 36 ∧ 3 ≤ m ∧ m ≤ maxSize t ∧ q ≤ maxLoad t

instance (t m q : ℕ) : Decidable (orderedMenu t m q) := by
  unfold orderedMenu; infer_instance

/-- The same predicate at Lean date `j = t - 1`. -/
def orderedMenuJ (j m q : ℕ) : Prop := orderedMenu (j + 1) m q

theorem maxSize_le_ten (t : ℕ) : maxSize t ≤ 10 := by
  unfold maxSize; split_ifs <;> omega

theorem maxSize_anti {t t' : ℕ} (h : t ≤ t') : maxSize t' ≤ maxSize t := by
  unfold maxSize; split_ifs <;> omega


theorem orderedMenu_size_le {t m q : ℕ} (h : orderedMenu t m q) : m ≤ 10 := by
  obtain ⟨_, _, _, h4, _⟩ := h
  exact h4.trans (maxSize_le_ten t)

theorem orderedMenu_load_le {t m q : ℕ} (h : orderedMenu t m q) : q ≤ 77 := by
  obtain ⟨_, _, _, _, h5⟩ := h
  unfold maxLoad at h5; split_ifs at h5 <;> omega

/-- A smaller size stays on the menu (sizes start at 3). -/
theorem orderedMenu_mono_size {t m m' q : ℕ} (h : orderedMenu t m q) (h3 : 3 ≤ m') (hm : m' ≤ m) :
    orderedMenu t m' q :=
  ⟨h.1, h.2.1, h3, hm.trans h.2.2.2.1, h.2.2.2.2⟩

/-- A smaller load stays on the menu. -/
theorem orderedMenu_mono_load {t m q q' : ℕ} (h : orderedMenu t m q) (hq : q' ≤ q) :
    orderedMenu t m q' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hq.trans h.2.2.2.2⟩

/-- Later dates have fewer sizes: a size on the menu at a later date is on it at every earlier date
of the same or earlier band, as long as the earlier date is at least 27. -/
theorem orderedMenu_size_earlier {t t' m q : ℕ} (h : orderedMenu t' m q) (ht : t ≤ t') (h27 : 27 ≤ t)
    (hq : q ≤ maxLoad t) : orderedMenu t m q :=
  ⟨h27, ht.trans h.2.1, h.2.2.1, h.2.2.2.1.trans (maxSize_anti ht), hq⟩

theorem menu_t33 {m q : ℕ} : orderedMenu 33 m q ↔ 3 ≤ m ∧ m ≤ 8 ∧ q ≤ 77 := by
  unfold orderedMenu maxSize maxLoad
  constructor
  · rintro ⟨_, _, h3, h8, hq⟩
    simp at h8 hq
    exact ⟨h3, h8, hq⟩
  · rintro ⟨h3, h8, hq⟩
    refine ⟨by norm_num, by norm_num, h3, by simpa using h8, by simpa using hq⟩

theorem menu_late {t m q : ℕ} (h34 : 34 ≤ t) (h36 : t ≤ 36) :
    orderedMenu t m q ↔ 3 ≤ m ∧ m ≤ 6 ∧ q ≤ 77 := by
  unfold orderedMenu maxSize maxLoad
  have a : ¬ t ≤ 32 := by omega
  have b : t ≠ 33 := by omega
  simp only [a, b, if_false]
  constructor
  · rintro ⟨_, _, h3, h6, hq⟩
    exact ⟨h3, h6, hq⟩
  · rintro ⟨h3, h6, hq⟩
    exact ⟨by omega, h36, h3, h6, hq⟩

theorem menu_early {t m q : ℕ} (h27 : 27 ≤ t) (h32 : t ≤ 32) :
    orderedMenu t m q ↔ 3 ≤ m ∧ m ≤ 10 ∧ q ≤ 53 := by
  unfold orderedMenu maxSize maxLoad
  simp only [h32, if_true]
  constructor
  · rintro ⟨_, _, h3, h10, h53⟩
    exact ⟨h3, h10, h53⟩
  · rintro ⟨h3, h10, h53⟩
    exact ⟨h27, by omega, h3, h10, h53⟩

#print axioms maxSize_le_ten
#print axioms maxSize_anti
#print axioms orderedMenu_size_le
#print axioms orderedMenu_load_le
#print axioms orderedMenu_mono_size
#print axioms orderedMenu_mono_load
#print axioms orderedMenu_size_earlier
#print axioms menu_t33
#print axioms menu_late
#print axioms menu_early

end Uniform2754.OrderedMenu
