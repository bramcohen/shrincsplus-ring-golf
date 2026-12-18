import Uniform2754HighSourceOrderedEventCompanion
/-!
The b-process: histories of a helper that starts off the target's site (amine-s1), first half: definitions and deterministic lemmas.  DRAFT, UNTESTED (not built).  No `sorry`.

`stB y d` is the status of `y` at date `t0 + d`: `c` if it stands on the target's site, else `x` if it stood on it at an earlier date of the block (departed), else `p l` if it was at a pin site `PS l t` of the cone at some date (first label `l`),
else `b`.  The resolution bits are those of `hist`.  The history carries no site.
* `bhist_early` : `bhist` at day `d` is invariant under overwriting the direction bits from date `t0 + d` on, so `Hi` and `bhist d = h` is `Exposed` at `t0 + d`.
* `stB_*` : status readouts; `succ_*` : the status one day later, from each status (deterministic).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

/-- `y` stands on the target's site at date `t`. -/
def onS (y : Ticket) (t : ℕ) : Prop := (Event.path k y).site t = (Event.path k x).site t

/-- The first pin label whose site set contains the position of `y` at date `t`. -/
def pinAt (y : Ticket) (t : ℕ) : Option (Fin 4) :=
  if (Event.path k y).site t ∈ PS 0 t then some 0
  else if (Event.path k y).site t ∈ PS 1 t then some 1
  else if (Event.path k y).site t ∈ PS 2 t then some 2
  else if (Event.path k y).site t ∈ PS 3 t then some 3
  else none

/-- The label of the first pin in the block up to day `d`. -/
def pinEver (y : Ticket) : ℕ → Option (Fin 4)
  | 0 => pinAt k PS y t0
  | d + 1 => match pinEver y d with
    | some l => some l
    | none => pinAt k PS y (t0 + (d + 1))

def pinSt : Option (Fin 4) → St
  | some l => St.p l
  | none => St.b

def stB (y : Ticket) (d : ℕ) : St :=
  if onS k x y (t0 + d) then St.c
  else if (∃ j, j < d ∧ onS k x y (t0 + j)) then St.x
  else pinSt (pinEver k t0 PS y d)

def bhist (y : Ticket) (d : ℕ) : Res × St := ((hist k x t0 y d).1, stB k x t0 PS y d)

theorem pinAt_some {y : Ticket} {t : ℕ} {l : Fin 4} (h : pinAt k PS y t = some l) :
    (Event.path k y).site t ∈ PS l t := by
  unfold pinAt at h
  split_ifs at h with h0 h1 h2 h3
  · cases h; exact h0
  · cases h; exact h1
  · cases h; exact h2
  · cases h; exact h3

theorem pinAt_none {y : Ticket} {t : ℕ} (h : pinAt k PS y t = none) (l : Fin 4) :
    (Event.path k y).site t ∉ PS l t := by
  unfold pinAt at h
  intro hm
  fin_cases l <;> simp_all <;> split_ifs at h <;> simp_all

theorem pinAt_some_of_mem {y : Ticket} {t : ℕ} {l : Fin 4} (h : (Event.path k y).site t ∈ PS l t) :
    ∃ l', pinAt k PS y t = some l' := by
  unfold pinAt
  split_ifs <;> first | exact ⟨_, rfl⟩ | (exfalso; fin_cases l <;> simp_all)

/-- Sites before date `a` do not change when bits from `a` on are overwritten. -/
theorem site_early {n : ℕ} (y : Ticket) (a : ℕ) (b : Bits n) (t : ℕ) (ht : t ≤ a) (h46 : t ≤ 46) :
    (Event.path k (Wide.replace y a b)).site t = (Event.path k y).site t :=
  Wide.start k y a b ht h46

theorem pinAt_early {n : ℕ} (y : Ticket) (a : ℕ) (b : Bits n) (t : ℕ) (ht : t ≤ a) (h46 : t ≤ 46) :
    pinAt k PS (Wide.replace y a b) t = pinAt k PS y t := by
  unfold pinAt
  rw [site_early k y a b t ht h46]

theorem pinEver_early {n : ℕ} (y : Ticket) (a : ℕ) (b : Bits n) :
    ∀ d, t0 + d ≤ a → t0 + d ≤ 46 →
      pinEver k t0 PS (Wide.replace y a b) d = pinEver k t0 PS y d := by
  intro d
  induction d with
  | zero =>
    intro ha h46
    simp only [pinEver]
    exact pinAt_early k PS y a b t0 (by omega) (by omega)
  | succ d ih =>
    intro ha h46
    simp only [pinEver]
    rw [ih (by omega) (by omega), pinAt_early k PS y a b (t0 + (d + 1)) (by omega) (by omega)]

theorem stB_early {n : ℕ} (y : Ticket) (a : ℕ) (b : Bits n) (d : ℕ) (hd : t0 + d ≤ 46)
    (ha : t0 + d ≤ a) :
    stB k x t0 PS (Wide.replace y a b) d = stB k x t0 PS y d := by
  have e1 : onS k x (Wide.replace y a b) (t0 + d) ↔ onS k x y (t0 + d) := by
    unfold onS
    rw [site_early k y a b (t0 + d) ha hd]
  have e2 : (∃ j, j < d ∧ onS k x (Wide.replace y a b) (t0 + j)) ↔ (∃ j, j < d ∧ onS k x y (t0 + j)) := by
    refine exists_congr fun j => and_congr_right fun hj => ?_
    unfold onS
    rw [site_early k y a b (t0 + j) (by omega) (by omega)]
  unfold stB
  rw [pinEver_early k t0 PS y a b d ha hd]
  simp only [e1, e2]

theorem bhist_early {n : ℕ} (y : Ticket) (a : ℕ) (b : Bits n) (d : ℕ) (hd : t0 + d ≤ 46)
    (ha : t0 + d ≤ a) :
    bhist k x t0 PS (Wide.replace y a b) d = bhist k x t0 PS y d := by
  unfold bhist
  rw [hist_early k x t0 y a b d hd ha, stB_early k x t0 PS y a b d hd ha]

theorem exposed_bhist {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (d : ℕ) (hd : t0 + d ≤ 46)
    (h : Res × St) : Exposed k (t0 + d) (fun y => Hi y ∧ bhist k x t0 PS y d = h) := by
  intro a ha n y b e
  refine ⟨hexp.later (by omega) a ha n y b e.1, ?_⟩
  rw [bhist_early k x t0 PS y a b d hd ha]
  exact e.2

/-! Status readouts. -/

theorem stB_c_iff (y : Ticket) (d : ℕ) : stB k x t0 PS y d = St.c ↔ onS k x y (t0 + d) := by
  unfold stB
  by_cases h1 : onS k x y (t0 + d)
  · simp [h1]
  · by_cases h2 : ∃ j, j < d ∧ onS k x y (t0 + j)
    · simp [h1, h2]
    · cases pinEver k t0 PS y d <;> simp [h1, h2, pinSt]

theorem stB_x_iff (y : Ticket) (d : ℕ) :
    stB k x t0 PS y d = St.x ↔ (¬ onS k x y (t0 + d) ∧ ∃ j, j < d ∧ onS k x y (t0 + j)) := by
  unfold stB
  by_cases h1 : onS k x y (t0 + d)
  · simp [h1]
  · by_cases h2 : ∃ j, j < d ∧ onS k x y (t0 + j)
    · simp [h1, h2]
    · cases pinEver k t0 PS y d <;> simp [h1, h2, pinSt]

theorem stB_b_iff (y : Ticket) (d : ℕ) :
    stB k x t0 PS y d = St.b ↔ (¬ onS k x y (t0 + d) ∧ ¬ (∃ j, j < d ∧ onS k x y (t0 + j)) ∧
      pinEver k t0 PS y d = none) := by
  unfold stB
  by_cases h1 : onS k x y (t0 + d)
  · simp [h1]
  · by_cases h2 : ∃ j, j < d ∧ onS k x y (t0 + j)
    · simp [h1, h2]
    · cases hp : pinEver k t0 PS y d <;> simp [h1, h2, pinSt, hp]

theorem stB_p_iff (y : Ticket) (d : ℕ) (l : Fin 4) :
    stB k x t0 PS y d = St.p l ↔ (¬ onS k x y (t0 + d) ∧ ¬ (∃ j, j < d ∧ onS k x y (t0 + j)) ∧
      pinEver k t0 PS y d = some l) := by
  unfold stB
  by_cases h1 : onS k x y (t0 + d)
  · simp [h1]
  · by_cases h2 : ∃ j, j < d ∧ onS k x y (t0 + j)
    · simp [h1, h2]
    · cases hp : pinEver k t0 PS y d <;> simp [h1, h2, pinSt, hp]

/-! The status one day later. -/

theorem succ_from_b (y : Ticket) (d : ℕ) (h : stB k x t0 PS y d = St.b) :
    stB k x t0 PS y (d + 1) =
      if onS k x y (t0 + (d + 1)) then St.c else pinSt (pinAt k PS y (t0 + (d + 1))) := by
  obtain ⟨h1, h2, h3⟩ := (stB_b_iff k x t0 PS y d).mp h
  unfold stB
  by_cases h4 : onS k x y (t0 + (d + 1))
  · simp [h4]
  · have h5 : ¬ ∃ j, j < d + 1 ∧ onS k x y (t0 + j) := by
      rintro ⟨j, hj, hon⟩
      by_cases hjd : j = d
      · subst hjd; exact h1 hon
      · exact h2 ⟨j, by omega, hon⟩
    have e : pinEver k t0 PS y (d + 1) = pinAt k PS y (t0 + (d + 1)) := by
      simp only [pinEver, h3]
    rw [if_neg h4, if_neg h5, if_neg h4, e]

theorem succ_from_c (y : Ticket) (d : ℕ) (h : onS k x y (t0 + d)) :
    stB k x t0 PS y (d + 1) = if onS k x y (t0 + (d + 1)) then St.c else St.x := by
  unfold stB
  by_cases h4 : onS k x y (t0 + (d + 1))
  · simp [h4]
  · have h5 : ∃ j, j < d + 1 ∧ onS k x y (t0 + j) := ⟨d, by omega, h⟩
    rw [if_neg h4, if_pos h5, if_neg h4]

theorem succ_from_x (y : Ticket) (d : ℕ) (h : stB k x t0 PS y d = St.x)
    (hn : ¬ onS k x y (t0 + (d + 1))) : stB k x t0 PS y (d + 1) = St.x := by
  obtain ⟨_, j, hj, hon⟩ := (stB_x_iff k x t0 PS y d).mp h
  unfold stB
  have h5 : ∃ j, j < d + 1 ∧ onS k x y (t0 + j) := ⟨j, by omega, hon⟩
  rw [if_neg hn, if_pos h5]

theorem succ_from_p (y : Ticket) (d : ℕ) (l : Fin 4) (h : stB k x t0 PS y d = St.p l)
    (hn : ¬ onS k x y (t0 + (d + 1))) : stB k x t0 PS y (d + 1) = St.p l := by
  obtain ⟨h1, h2, h3⟩ := (stB_p_iff k x t0 PS y d l).mp h
  unfold stB
  have h5 : ¬ ∃ j, j < d + 1 ∧ onS k x y (t0 + j) := by
    rintro ⟨j, hj, hon⟩
    by_cases hjd : j = d
    · subst hjd; exact h1 hon
    · exact h2 ⟨j, by omega, hon⟩
  have e : pinEver k t0 PS y (d + 1) = some l := by
    simp only [pinEver, h3]
  rw [if_neg hn, if_neg h5, e]
  rfl

/-- The bits of `bhist` are the bits of `hist`. -/
theorem bhist_succ_bits (d : Fin 4) (y : Ticket) :
    (bhist k x t0 PS y (d.val + 1)).1 =
      Function.update (bhist k x t0 PS y d.val).1 d (decide (resolves k x y (t0 + d.val))) := by
  have := hist_succ k x t0 d y
  unfold bhist
  rw [this]

#print axioms bhist_early
#print axioms succ_from_b
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
