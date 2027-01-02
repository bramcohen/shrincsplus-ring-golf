import Uniform2752QuietGroup
import Alias29ContactsGuardTerms
import Uniform2752QuietFeeMono

/-! Statement and proofs.

New module: the actual guard fee is a `FlatFn` test function.
For a center site `c` and `θ ≥ 0` put
`guardFeeFn θ c e = (guardLaw H).ev (fun col => Moment.fee θ (fraction c (couple (e, col))))`,
the summand of `hGV2` (`Uniform2752FinalPModelTermV2`) through `guardData` (`guardFee_eq`).

(i) `Moment.fee_mono` (Uniform2752QuietFeeMono): `Moment.fee θ` is nondecreasing on `0 ≤ x` for `0 ≤ θ`. (For `θ > 0` it is
`x^2/(4θ)` below `2θ`, so the condition `0 ≤ x` is needed; fractions are nonnegative.)
(ii) `guard_update_mono` / `pass_update_mono`: replacing one helper End `x` that affects no
target (`¬Affects x b`) by any `y` keeps `Guard`, hence does not decrease `Masks.pass` for
nonnegative weights. `pass_update_eq`: two such inert Ends give the same `pass`.
(iii) `guardFee_flat`: `FlatFn c (guardFeeFn θ c)`.
Inert sites: a helper at `s` with `s ≠ c`, `s ∉ regions c` affects no `realize c i`
(`affectsTouch`, `touchSupport`, `loc`); `c + 1` is such a site (`regionEnd`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

/-! ### (i) The fee is monotone: `Moment.fee_mono`; nonnegativity from it -/

private theorem fee_nonneg_local {b x : ℚ} (hb : 0 ≤ b) (hx : 0 ≤ x) : 0 ≤ Moment.fee b x := by
  have z : Moment.fee b 0 = 0 := by
    unfold Moment.fee Moment.cut
    rw [min_eq_left (by linarith)]
    simp
  exact z ▸ Moment.fee_mono hb le_rfl hx

/-! ### (ii) Guard and pass are monotone in helper flags -/

section Guard
variable {H : Type} [DecidableEq H]

private theorem exists_update {P : End → Prop} (a : H → End) (j : H) {x : End} (y : End)
    (hx : ¬ P x) (h : ∃ k, P (Function.update a j x k)) :
    ∃ k, P (Function.update a j y k) := by
  obtain ⟨k, hk⟩ := h
  by_cases e : k = j
  · subst e
    simp at hk
    exact (hx hk).elim
  · exact ⟨k, by simpa [Function.update_of_ne e] using hk⟩

/-- Replacing a helper End that supplies no atom of `Guard · b` by any End keeps `Guard`. -/
theorem guard_update_mono (a : H → End) (j : H) {x : End} (y : End) {b : End}
    (hx : ¬ Affects x b) (h : Guard (Function.update a j x) b) :
    Guard (Function.update a j y) b := by
  obtain ⟨s, t, r⟩ := h
  refine ⟨exists_update (P := fun z => GuardS z b) a j y (fun h => hx (Or.inr (Or.inl h))) s,
    exists_update (P := fun z => GuardT z b) a j y (fun h => hx (Or.inr (Or.inr (Or.inl h)))) t, ?_⟩
  rcases r with r | r
  · exact Or.inl (exists_update (P := fun z => GuardR z b) a j y (fun h => hx (Or.inl h)) r)
  · exact Or.inr fun v =>
      exists_update (P := fun z => GuardX z b v) a j y (fun h => hx (Or.inr (Or.inr (Or.inr ⟨v, h⟩)))) (r v)

variable {T : Type} [Fintype T] (ρ : T → ℚ) (target : T → End)

/-- `pass` does not decrease when an inert helper End is replaced by any End. -/
theorem pass_update_mono (hρ : ∀ i, 0 ≤ ρ i) (a : H → End) (j : H) {x : End} (y : End)
    (hx : ∀ i, ¬ Affects x (target i)) :
    Masks.pass ρ target (Function.update a j x) ≤ Masks.pass ρ target (Function.update a j y) := by
  unfold Masks.pass
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hρ i)
  unfold Masks.ind
  by_cases g : Guard (Function.update a j x) (target i)
  · rw [if_pos g, if_pos (guard_update_mono a j y (hx i) g)]
  · rw [if_neg g]
    split <;> norm_num

/-- Two inert helper Ends give the same `pass`. -/
theorem pass_update_eq (a : H → End) (j : H) {x y : End}
    (hx : ∀ i, ¬ Affects x (target i)) (hy : ∀ i, ¬ Affects y (target i)) :
    Masks.pass ρ target (Function.update a j x) = Masks.pass ρ target (Function.update a j y) := by
  unfold Masks.pass
  refine sum_congr rfl fun i _ => ?_
  have e : Guard (Function.update a j x) (target i) ↔ Guard (Function.update a j y) (target i) :=
    ⟨guard_update_mono a j y (hx i), guard_update_mono a j x (hy i)⟩
  unfold Masks.ind
  rw [if_congr e rfl rfl]

end Guard

/-! ### (iii) The guard fee is a `FlatFn` -/

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The guard fee at center `c` as a function of the helper sites. -/
def guardFeeFn (θ : ℚ) (c : Site) (e : H → Site) : ℚ :=
  (guardLaw H).ev fun col => Moment.fee θ (PhysicalRanks.fraction c (couple (e, col)))

/-- The `hGV2` summand is `guardFeeFn` at the helpers' end sites. -/
theorem guardFee_eq (θ : ℚ) (p : H → Path) (v : Word44) :
    (guardLaw H).ev (fun col => Moment.fee θ ((guardData p).g v col)) =
      guardFeeFn θ ((fromRoute v).site 44) (fun j => (p j).site 44) := rfl

theorem fraction_update (c : Site) (e : H → Site) (col : H → Column) (j : H) (s : Site) :
    PhysicalRanks.fraction c (couple (Function.update e j s, col)) =
      Masks.pass PhysicalRanks.uniform (realize c)
        (Function.update (fun h => realize (e h) (col h)) j (realize s (col j))) := by
  unfold PhysicalRanks.fraction
  congr 1
  funext h
  by_cases e' : h = j
  · subst e'
    simp [decode, couple]
  · simp [decode, couple, Function.update_of_ne e']

/-- A helper at a site that is neither the center nor a region site affects no target. -/
theorem inert {c s : Site} (hc : s ≠ c) (hr : s ∉ regions c) (col : Column) (i : Column) :
    ¬ Affects (realize s col) (realize c i) :=
  fun h => hr (loc hc (touchSupport (affectsTouch h)))

theorem succ_ne (c : Site) : c + 1 ≠ c := by
  intro e
  have t : (1 : Site) = 0 := add_left_cancel (e.trans (add_zero c).symm)
  exact (by decide : (1 : Site) ≠ 0) t

theorem inert_succ (c : Site) (col i : Column) : ¬ Affects (realize (c + 1) col) (realize c i) :=
  inert (succ_ne c) (regionEnd c).2 col i

theorem uniform_nonneg (i : Column) : 0 ≤ PhysicalRanks.uniform i := by norm_num [PhysicalRanks.uniform]

theorem ev_mono {ι : Type} [Fintype ι] (μ : RateAudit.Law ι) {f g : ι → ℚ}
    (h : ∀ i, f i ≤ g i) : μ.ev f ≤ μ.ev g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

/-- Moving helper `j` from the inert site `c + 1` to any site does not decrease the fee. -/
theorem guardFee_update_mono {θ : ℚ} (hθ : 0 ≤ θ) (c : Site) (e : H → Site) (j : H) (s : Site) :
    guardFeeFn θ c (Function.update e j (c + 1)) ≤ guardFeeFn θ c (Function.update e j s) := by
  refine ev_mono _ fun col => ?_
  refine Moment.fee_mono hθ (fractionPos _ _) ?_
  rw [fraction_update, fraction_update]
  exact pass_update_mono PhysicalRanks.uniform (realize c) uniform_nonneg _ j _ (inert_succ c (col j))

theorem guardFee_flat {θ : ℚ} (hθ : 0 ≤ θ) (c : Site) :
    FlatFn c (guardFeeFn (H := H) θ c) where
  nn e := sum_nonneg fun col _ =>
    mul_nonneg ((guardLaw H).pos col)
      (fee_nonneg_local hθ (fractionPos _ _))
  flat e j s hc hr := by
    unfold guardFeeFn
    refine sum_congr rfl fun col _ => ?_
    dsimp only
    rw [fraction_update, fraction_update,
      pass_update_eq PhysicalRanks.uniform (realize c) _ j (inert hc hr (col j)) (inert_succ c (col j))]
  mono e j v _ := guardFee_update_mono hθ c e j v
  cen e j := guardFee_update_mono hθ c e j c

end
end Short2755.Primary.RootGame.Alias29.Reentry
