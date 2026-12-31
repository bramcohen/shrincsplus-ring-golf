import RateBridge
import Uniform2752MaskAverage

/-!
# Common preparation for the 2,752 reader: the finite tag core (R4 interface)

`docs/reduction/ReaderPreparation2752.md` §§1-4, the part that does not depend on the physical rows.

* `Leaves K Z`: a finite tree of positive leaves `z` with rational mass `p z` and key `key z`;
  `mass k = ∑_{key z = k} p z`. Equation (1) of the note is the hypothesis
  `Pr[= k | λ] = ofReal (mass k)` (`Leaves.Represents`); under it `ev_eq` rewrites any
  `expectedValue λ f` as the finite leaf sum `∑ z, p z * f (key z)`.
* `Tags`: the live tags `b` (leaf with positive selector weight), weight `w b`, key `tagKey b`,
  with the selector normalization `tag_mass` (the `w` over a live key sum to its mass).
* `Tags.xi k : Law (Option B)`: `ξ_k(some b) = [tagKey b = k] w b / mass k` at live keys, the point mass
  at `none` elsewhere.
* `Tags.rect`: the rectangular identity (2), `mass k * ξ_k(some b) = [tagKey b = k] w b` for every `k, b`.
* `Tags.amount` and `Tags.expect`: the amount of §3 and the first two lines of (3),
  `expectedValue λ amount = ∑_{¬usable (key z)} p z + ∑ b, w b * a b`.

Worker 11 (R6, R8, R11) consumes `Tags`, `xi`, `rect`, `amount` and `expect`; the physical instance
(`prepare2752`: leaves, tags and (1) from R1 and R5) fills a `Tags` value.
-/
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

namespace Uniform2752.Reader.Prep
open Finset OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RateAudit (Law)
open scoped ENNReal Classical
noncomputable section

/-- A finite tree of leaves with rational masses and keys. -/
structure Leaves (K Z : Type) [Fintype Z] where
  p : Z → ℚ
  p_nn : ∀ z, 0 ≤ p z
  key : Z → K

variable {K Z : Type} [Fintype Z] [DecidableEq K]

namespace Leaves
variable (L : Leaves K Z)

/-- The total leaf mass at a key. -/
def mass (k : K) : ℚ := ∑ z ∈ univ.filter (fun z => L.key z = k), L.p z

theorem mass_nn (k : K) : 0 ≤ L.mass k :=
  sum_nonneg fun z _ => L.p_nn z

/-- Equation (1): the key law `λ` is the pushforward of the leaf masses. -/
def Represents (lam : ProbComp K) : Prop := ∀ k, Pr[= k | lam] = ENNReal.ofReal (L.mass k : ℝ)

theorem mass_eq_zero {k : K} (hk : k ∉ univ.image L.key) : L.mass k = 0 := by
  refine sum_eq_zero fun z hz => ?_
  exact absurd (mem_image_of_mem L.key (mem_univ z)) (by simpa [(mem_filter.mp hz).2] using hk)

/-- Any expectation under a represented key law is the finite leaf sum. -/
theorem ev_eq {lam : ProbComp K} (h : L.Represents lam) (f : K → ℝ≥0∞) :
    expectedValue lam f = ∑ z, ENNReal.ofReal (L.p z : ℝ) * f (L.key z) := by
  rw [expectedValue_def]
  have hz : ∀ k ∉ univ.image L.key, Pr[= k | lam] * f k = 0 := by
    intro k hk; rw [h k, L.mass_eq_zero hk]; simp
  rw [tsum_eq_sum (s := univ.image L.key) (fun k hk => hz k hk)]
  have hfib : ∀ k ∈ univ.image L.key, Pr[= k | lam] * f k =
      ∑ z ∈ univ.filter (fun z => L.key z = k), ENNReal.ofReal (L.p z : ℝ) * f (L.key z) := by
    intro k _
    rw [h k, mass, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg
      (fun z _ => Rat.cast_nonneg.mpr (L.p_nn z)), sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [sum_congr rfl hfib]
  exact sum_fiberwise_of_maps_to (fun z _ => mem_image_of_mem L.key (mem_univ z)) _
end Leaves

/-- The live tags of §2 over a leaf tree. -/
structure Tags (K Z : Type) [Fintype Z] [DecidableEq K] extends Leaves K Z where
  B : Type
  [fB : Fintype B]
  w : B → ℚ
  w_nn : ∀ b, 0 ≤ w b
  tagKey : B → K
  live : K → Prop
  [dLive : DecidablePred live]
  live_pos : ∀ k, live k → 0 < toLeaves.mass k
  tag_live : ∀ b, live (tagKey b)
  /-- The selector normalization: at a live key the tag weights sum to the key's mass. -/
  tag_mass : ∀ k, live k → ∑ b ∈ univ.filter (fun b => tagKey b = k), w b = toLeaves.mass k

attribute [instance] Tags.fB Tags.dLive

namespace Tags
variable (T : Tags K Z)

/-- The point mass at `none`. -/
def none_law : Law (Option T.B) :=
  ⟨fun o => if o = none then 1 else 0, fun o => by split <;> norm_num, by
    rw [Fintype.sum_option]; simp⟩

/-- The tag law `ξ_k` of §2. -/
def xi (k : K) : Law (Option T.B) :=
  if h : T.live k then
    ⟨fun o => match o with
      | none => 0
      | some b => if T.tagKey b = k then T.w b / T.mass k else 0,
     fun o => by
      rcases o with _ | b
      · exact le_rfl
      · dsimp only; split
        · exact div_nonneg (T.w_nn b) (T.mass_nn k)
        · exact le_rfl,
     by
      rw [Fintype.sum_option, zero_add, ← sum_filter, ← sum_div, T.tag_mass k h]
      exact div_self (T.live_pos k h).ne'⟩
  else T.none_law

/-- Equation (2), the rectangular identity, at every key and tag. -/
theorem rect (k : K) (b : T.B) :
    T.mass k * (T.xi k).wt (some b) = if T.tagKey b = k then T.w b else 0 := by
  by_cases hb : T.tagKey b = k
  · have hl : T.live k := hb ▸ T.tag_live b
    simp only [xi, dif_pos hl, if_pos hb]
    exact mul_div_cancel₀ _ (T.live_pos k hl).ne'
  · rw [if_neg hb]
    by_cases hl : T.live k
    · simp [xi, dif_pos hl, if_neg hb]
    · simp [xi, dif_neg hl, none_law]

theorem xi_none_of_live {k : K} (hl : T.live k) : (T.xi k).wt none = 0 := by
  simp [xi, dif_pos hl]

/-- The amount of §3: on usable keys the `ξ_k`-weighted tag values, one on unusable keys. -/
def amount (usable : K → Prop) [DecidablePred usable] (a : T.B → ℝ≥0∞) (k : K) : ℝ≥0∞ :=
  if usable k then ∑ b, ENNReal.ofReal ((T.xi k).wt (some b) : ℝ) * a b else 1

/-- The first two lines of (3): the key expectation of the amount is the unusable leaf mass plus the
tag-weighted values. Needs only that live keys are usable. -/
theorem expect {lam : ProbComp K} (h : T.Represents lam) (usable : K → Prop) [DecidablePred usable] (a : T.B → ℝ≥0∞)
    (hu : ∀ k, T.live k → usable k) :
    expectedValue lam (T.amount usable a) =
      (∑ z ∈ univ.filter (fun z => ¬usable (T.key z)), ENNReal.ofReal (T.p z : ℝ)) +
        ∑ b, ENNReal.ofReal (T.w b : ℝ) * a b := by
  rw [T.toLeaves.ev_eq h]
  rw [← sum_filter_add_sum_filter_not univ (fun z => usable (T.key z)), add_comm]
  congr 1
  · refine sum_congr rfl fun z hz => ?_
    simp [amount, if_neg (mem_filter.mp hz).2]
  · -- regroup the usable leaves by key
    have step1 : ∑ z ∈ univ.filter (fun z => usable (T.key z)),
        ENNReal.ofReal (T.p z : ℝ) * T.amount usable a (T.key z) =
        ∑ k ∈ (univ.filter (fun z => usable (T.key z))).image T.key,
          ENNReal.ofReal (T.mass k : ℝ) * ∑ b, ENNReal.ofReal ((T.xi k).wt (some b) : ℝ) * a b := by
      rw [← sum_fiberwise_of_maps_to (g := T.key)
        (fun z hz => mem_image_of_mem T.key hz)]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨z0, hz0, rfl⟩ := mem_image.mp hk
      have huk : usable (T.key z0) := (mem_filter.mp hz0).2
      rw [Leaves.mass, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg
        (fun z _ => Rat.cast_nonneg.mpr (T.p_nn z)), sum_mul, filter_filter]
      refine sum_congr ?_ fun z hz => ?_
      · ext z; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨_, e⟩; exact e
        · intro e; exact ⟨e ▸ huk, e⟩
      · rw [(mem_filter.mp hz).2]; simp [amount, if_pos huk]
    rw [step1]
    have step2 : ∀ k, ENNReal.ofReal (T.mass k : ℝ) *
        ∑ b, ENNReal.ofReal ((T.xi k).wt (some b) : ℝ) * a b =
        ∑ b, (if T.tagKey b = k then ENNReal.ofReal (T.w b : ℝ) else 0) * a b := by
      intro k
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (T.mass_nn k)), ← Rat.cast_mul,
        T.rect k b]
      split <;> simp
    rw [sum_congr rfl fun k _ => step2 k, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have hk : T.tagKey b ∈ (univ.filter (fun z => usable (T.key z))).image T.key := by
      have hpos := T.live_pos _ (T.tag_live b)
      obtain ⟨z, hz, hp⟩ : ∃ z ∈ univ.filter (fun z => T.key z = T.tagKey b), 0 < T.p z := by
        by_contra hne
        push Not at hne
        exact absurd (sum_nonpos hne) (not_le.mpr hpos)
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2 ▸
        hu _ (T.tag_live b)⟩, (mem_filter.mp hz).2⟩
    rw [← sum_mul, sum_ite_eq, if_pos hk]
end Tags

#print axioms Leaves.ev_eq
#print axioms Tags.rect
#print axioms Tags.expect
end
end Uniform2752.Reader.Prep
