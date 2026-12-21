import Mathlib.Algebra.Order.Field.Basic
/-!
UNTESTED (not built by the author).

Piece (11) of the ordered branch of the end review (`docs/Uniform2754ChainRepairPhysicalEndReview.md`,
"Optional extension to 37-44"): which sizes are priced at the extension dates, as a decidable predicate.

From the text: "At 37-40 price sizes 3-10 only.  At 42-44 the full minimal-cover list ends by size ten.  At 41
an independent finite interval recurrence confirms the maximum size is seventeen.  For every shape above
size ten keep ten prescribed owners including its near edge and three shallow roles ...  charging the
maximum near multiplier sixteen."

* `extMaxSize t`: the largest size at review date `t` (37..44);
* `extMenu t m`: size `m` is priced at date `t`;
* `prescribedOwners m`: the number of owners kept for a shape of size `m` (capped at ten);
* `nearMultiplier`: the maximum near multiplier, sixteen.

Consumer: the sizes of the 37..44 extension of the ordered branch, next to `OrderedMenu` (dates 27..36),
`OrderedGuard` (cohort units) and `OrderedOmission` (omission places).  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedExtension

/-- The largest priced size at review date `t` of the extension (37..44). -/
def extMaxSize (t : ℕ) : ℕ := if t = 41 then 17 else 10

/-- Size `m` is priced at date `t` (37..44). -/
def extMenu (t m : ℕ) : Prop := 37 ≤ t ∧ t ≤ 44 ∧ 3 ≤ m ∧ m ≤ extMaxSize t

instance (t m : ℕ) : Decidable (extMenu t m) := by
  unfold extMenu; infer_instance

/-- Owners kept for a shape of size `m`: all of them up to ten, ten above. -/
def prescribedOwners (m : ℕ) : ℕ := min m 10

/-- The maximum near multiplier charged for shapes above size ten. -/
def nearMultiplier : ℕ := 16

theorem extMaxSize_le (t : ℕ) : extMaxSize t ≤ 17 := by
  unfold extMaxSize; split_ifs <;> omega

theorem ten_le_extMaxSize (t : ℕ) : 10 ≤ extMaxSize t := by
  unfold extMaxSize; split_ifs <;> omega

theorem extMaxSize_forty_one : extMaxSize 41 = 17 := by
  unfold extMaxSize; simp

theorem extMaxSize_of_ne {t : ℕ} (h : t ≠ 41) : extMaxSize t = 10 := by
  unfold extMaxSize; simp [h]

/-- Only date 41 prices sizes above ten. -/
theorem extMenu_gt_ten {t m : ℕ} (h : extMenu t m) (hm : 10 < m) : t = 41 := by
  obtain ⟨_, _, _, hle⟩ := h
  by_contra hne
  rw [extMaxSize_of_ne hne] at hle
  omega

theorem extMenu_mono_size {t m m' : ℕ} (h : extMenu t m) (h3 : 3 ≤ m') (hm : m' ≤ m) :
    extMenu t m' :=
  ⟨h.1, h.2.1, h3, hm.trans h.2.2.2⟩

theorem extMenu_size_le {t m : ℕ} (h : extMenu t m) : m ≤ 17 :=
  h.2.2.2.trans (extMaxSize_le t)

theorem prescribedOwners_le_ten (m : ℕ) : prescribedOwners m ≤ 10 := by
  unfold prescribedOwners; omega

theorem prescribedOwners_eq_of_le {m : ℕ} (h : m ≤ 10) : prescribedOwners m = m := by
  unfold prescribedOwners; omega

theorem prescribedOwners_eq_ten {m : ℕ} (h : 10 < m) : prescribedOwners m = 10 := by
  unfold prescribedOwners; omega

theorem prescribedOwners_mono {m m' : ℕ} (h : m ≤ m') : prescribedOwners m ≤ prescribedOwners m' := by
  unfold prescribedOwners; omega

#print axioms extMenu_gt_ten
#print axioms extMenu_mono_size
#print axioms prescribedOwners_mono

end Uniform2754.OrderedExtension
