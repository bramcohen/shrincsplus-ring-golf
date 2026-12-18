import Uniform2754HighSourceOrderedEventBStatus
import Uniform2754HighSourceOrderedEventInertGeo
/-!
The departed-companion leaf (danieljperry-c2, CH46).  No `sorry`.  Additive.

A helper that stands on the target's site at date `ref` and is off it at `ref + 1` (a departed companion):

* `InertRA k x y ref`: for the dates `ref < t ≤ ref + 10` it does not resolve day `t` and is not on the
  target's site at `t + 1` (the resolve and arrival parts of `EventObl.Inert`).  `departed_inertRA` proves it
  with no hypothesis beyond the departure.  `departed_leafRA` gives the `x` branch of `ClosureLeaf` in this form.
* `DepartedPins k PS y ref`: the pin dates `ref + 2 .. ref + 11` (the dates `t + 1` that `Inert` reads) at
  which the helper sits on a pin site.  This part is not a leaf: `PS` is a free parameter, and cone pins of
  depth `l` sit at offsets `1 ≤ |e| ≤ 2^(l+1)` from the target (`Departed.md`, "Pinned helpers"), inside the
  departed reach.  `departedPins_reach` is the pricing input: at every such date `u` the pinned site is a pin
  site at offset `≡ E` from the target with `1 ≤ |E| < 2^(u - ref)` (`DepartedGeo.Reach`).
  `Uniform2754HighSourceOrderedEventInertLeaf.lean` splits `Inert` as `InertRA` plus "no departed pins".

Geometry (`Uniform2754HighSourceOrderedEventInertGeo.lean`, `Uniform2754HighSourceOrderedDeparted.md` §0, §1):
`e = site y - site x (mod 2049)` obeys `e (t+1) = 2 e t + δ`, `δ ∈ {-1, 0, 1}`; after the departure `|e| = 1` and
`1 ≤ |e (ref + n)| < 2^n` keeps `2 e` off `{-1, 0, 1}` (both `Direct` readings) and `e` off `0` for ten days.
Even pins at the alias offsets `1024`, `1025` are reachable at the last pin date `ref + 11` (`2^11 > 1024`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable (k : Fin 3) (x : Ticket) (PS : Fin 4 → ℕ → Finset Site)

/-- The resolve and arrival parts of `Inert`: no resolve of day `t` and no arrival on the target's site at
`t + 1`, for `ref < t ≤ ref + 10`. -/
def InertRA (y : Ticket) (ref : ℕ) : Prop :=
  ∀ t, ref < t → t ≤ ref + 10 → ¬ resolves k x y t ∧ ¬ onS k x y (t + 1)

/-- The pin dates of `Inert`'s window (`ref + 2 .. ref + 11`) at which `y` sits on a pin site. -/
def DepartedPins (y : Ticket) (ref : ℕ) : Finset ℕ :=
  (Finset.Ioc (ref + 1) (ref + 11)).filter fun u => (pinAt k PS y u).isSome

/-- **The departed leaf** (resolve and arrival parts), with no hypothesis beyond the departure. -/
theorem departed_inertRA {y : Ticket} {ref : ℕ} (h0 : onS k x y ref) (h1 : ¬ onS k x y (ref + 1)) :
    InertRA k x y ref := by
  intro t ht ht'
  have fy := (Event.path k y).follows
  have fx := (Event.path k x).follows
  refine ⟨?_, DepartedGeo.departed_off _ _ _ _ fy fx ref h0 h1 t (Nat.le_of_lt ht) ht'⟩
  rintro (hr | ⟨hr, _⟩)
  · exact DepartedGeo.departed_not_visit _ _ _ _ fy fx ref h0 h1 t ht ht' hr
  · exact DepartedGeo.departed_not_send _ _ _ _ fy fx ref h0 h1 t ht ht' hr

/-- **The pin part, as a pricing input**: at a departed pin date `u` the helper is on a pin site `PS l u`, and
that site is at offset `≡ E` from the target with `1 ≤ |E| < 2^(u - ref)`. -/
theorem departedPins_reach {y : Ticket} {ref : ℕ} (h0 : onS k x y ref) (h1 : ¬ onS k x y (ref + 1))
    {u : ℕ} (hu : u ∈ DepartedPins k PS y ref) :
    ∃ l : Fin 4, (Event.path k y).site u ∈ PS l u ∧
      DepartedGeo.Reach (Event.path k x).site ref u ((Event.path k y).site u) := by
  unfold DepartedPins at hu
  rw [Finset.mem_filter, Finset.mem_Ioc] at hu
  obtain ⟨⟨hu1, _⟩, hp⟩ := hu
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hp
  exact ⟨l, pinAt_some k PS hl, DepartedGeo.departed_reach _ _ _ _ (Event.path k y).follows
    (Event.path k x).follows ref h0 h1 u (by omega)⟩

/-- The variant with `ref` the last on-site date before a later off-site date `T`. -/
theorem departed_inertRA_last {y : Ticket} {ref T : ℕ} (h0 : onS k x y ref) (hT : ref < T)
    (hoff : ∀ t, ref < t → t ≤ T → ¬ onS k x y t) : InertRA k x y ref :=
  departed_inertRA k x h0 (hoff (ref + 1) (by omega) (by omega))

/-- A helper whose block status is `x` at day 4 has a last on-site date `t0 + j`, `j < 4`, and is off the site
at `t0 + j + 1`. -/
theorem departed_of_stB_x (t0 : ℕ) {y : Ticket} (h : stB k x t0 PS y 4 = St.x) :
    ∃ j, j < 4 ∧ onS k x y (t0 + j) ∧ ¬ onS k x y (t0 + j + 1) := by
  unfold stB at h
  by_cases h4 : onS k x y (t0 + 4)
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases hj : ∃ j, j < 4 ∧ onS k x y (t0 + j)
  · by_cases h3 : onS k x y (t0 + 3)
    · exact ⟨3, by omega, h3, by rw [show t0 + 3 + 1 = t0 + 4 by omega]; exact h4⟩
    by_cases h2 : onS k x y (t0 + 2)
    · exact ⟨2, by omega, h2, by rw [show t0 + 2 + 1 = t0 + 3 by omega]; exact h3⟩
    by_cases h1 : onS k x y (t0 + 1)
    · exact ⟨1, by omega, h1, by rw [show t0 + 1 + 1 = t0 + 2 by omega]; exact h2⟩
    obtain ⟨j, hj4, hjS⟩ := hj
    have : j = 0 := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · rfl
      · exact (h1 hjS).elim
      · exact (h2 hjS).elim
      · exact (h3 hjS).elim
    subst this
    exact ⟨0, by omega, hjS, by rw [show t0 + 0 + 1 = t0 + 1 by omega]; exact h1⟩
  · rw [if_neg hj] at h
    unfold pinSt at h
    split at h <;> cases h

/-- **The `x` branch of the closure leaf** (resolve and arrival parts): a reference date `t0 ≤ ref ≤ t0 + 3`,
the last on-site date of the block, from which the helper is `InertRA`. -/
theorem departed_leafRA (t0 : ℕ) {y : Ticket} (h : stB k x t0 PS y 4 = St.x) :
    ∃ ref, t0 ≤ ref + 1 ∧ ref ≤ t0 + 3 ∧ onS k x y ref ∧ ¬ onS k x y (ref + 1) ∧ InertRA k x y ref := by
  obtain ⟨j, hj, h0, h1⟩ := departed_of_stB_x k x PS t0 h
  exact ⟨t0 + j, by omega, by omega, h0, h1, departed_inertRA k x h0 h1⟩

#print axioms departed_inertRA
#print axioms departedPins_reach
#print axioms departed_leafRA

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
