import Uniform2752FinalPGuardHistLink
import Alias29ContactsSaturation
import Alias29ContactsMix
import MomentPrice
import Alias29Saturate
import Uniform2752FinalPGuardTranslate

/-!
# The guard-fee convolution (`guard_fee_inputs`, G2 part 2)

Monotone replacement, fee facts, and the subset convolution of the guard fee.

* `Masks.replacementMono`: `Masks.replacement` for any `Φ` nondecreasing on `[0, ∞)`.
  `feeDominates` applies it with `Bounds`: helper laws `w` may be replaced by their `fill`.
* `Moment.feeMono`, `Moment.feeLinear`, `Moment.feeNonneg`, for `θ ≥ 0`:
  - `fee θ` is nondecreasing on `[0, ∞)`;
  - `fee θ x ≤ x · fee θ 1` on `[0, 1]`.
* `sumRestrict` and `averageInert`: helpers whose law has mass 1 and lives at site 1 can be
  dropped from the average. They cannot supply a guard of an end at site 0, by
  `affectsTouch`, `touchSupport`, `loc` and `regionEnd`.
* `expandAverage`: the law with side-arrival probabilities `p` is
  `Σ_s chooseMass p s · (the law with exactly the side helpers in s arriving)`.
* `condFeeBound`: each conditional cell is at most `cellGuardFee (card K) (min 4 |s|) θ`.
  - Cells `(1,0)`, `(2,0)`, `(1,1)` are exact. They are the `FastPairs.cell10/20/11_law`
    histogram sums, reached through `averageInert`.
  - Every other cell is `firstCell k t · fee θ 1`, by `feeLinear`, `condFirst` and `firstUpper`.
* `feeConv`, `feeConvRun`, for any target site `x`, through `translate`:
  - the guard fee is at most `Σ_s chooseMass p s · cellGuardFee (card K) (min 4 |s|) θ`;
  - that sum equals `Saturate.run (cellGuardFee (card K) · θ) (map p) 0`.

The hypotheses are jointly satisfiable: `0 ≤ θ`, `0 ≤ p h ≤ 1`, and for `feeDominates`, `Bounds`
for each helper. Take `θ = 0` and `p = 0`. For `Bounds x w a p`, take `w` the point mass at `x`
with `a = 1` and `p = 0`. No monotonicity of `cellGuardFee` in `t` is needed: buckets with
`t ≥ 4` use the `firstCell` branch directly.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Contacts.Masks
open Finset
open scoped Classical
noncomputable section

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- `replacement` for any nondecreasing `Φ` on `[0, ∞)`. -/
theorem replacementMono {T : Type} [Fintype T] (ρ : T → ℚ) (target : T → End)
    (μ ν : H → I → ℚ) (g : H → I → End) (Φ : ℚ → ℚ)
    (hΦ : ∀ x y, 0 ≤ x → x ≤ y → Φ x ≤ Φ y)
    (tr : ∀ t, 0 ≤ ρ t) (hp : ∀ h i, 0 ≤ μ h i) (hq : ∀ h i, 0 ≤ ν h i)
    (balance : ∀ h, ∑ i,μ h i = ∑ i,ν h i)
    (active : ∀ h i t, Affects (g h i) (target t) → μ h i ≤ ν h i) :
    average μ g (fun a => Φ (pass ρ target a)) ≤
    average ν g (fun a => Φ (pass ρ target a)) := by
  let π (h : H) (z : I × I) := move (μ h) (ν h) z.1 z.2
  have fst (h : H) (i : I) : (∑ j, if Prod.fst j=i then π h j else 0) = μ h i := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa [π] using moveRow (μ h) (ν h) (balance h) i
  have snd (h : H) (i : I) : (∑ j, if Prod.snd j=i then π h j else 0) = ν h i := by
    rw [Fintype.sum_prod_type]
    simpa [π] using moveCol (μ h) (ν h) (balance h) i
  rw [project μ g π Prod.fst fst,project ν g π Prod.snd snd]
  apply sum_le_sum
  intro y _
  by_cases z : ∏ h,π h (y h) = 0
  · simp [z]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun h _ =>
    movePos (μ h) (ν h) (hp h) (hq h) _ _))
  apply hΦ
  · exact sum_nonneg fun t _ => mul_nonneg (tr t) (by unfold ind;split <;> norm_num)
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (tr t)
  have mono : Guard (fun h => g h (y h).1) (target t) →
      Guard (fun h => g h (y h).2) (target t) := by
    rw [splitGuard,splitGuard]
    intro e i
    obtain ⟨h,f⟩ := e i
    have nz : π h (y h) ≠ 0 := fun u => z (prod_eq_zero (mem_univ h) u)
    rcases moveNZ (μ h) (ν h) _ _ nz with eq|lt
    · exact ⟨h,by simpa only [←eq] using f⟩
    · exact False.elim (lt.not_ge (active h _ t (suppliesAffects f)))
  unfold ind
  split
  · rename_i w;rw [if_pos (mono w)]
  · split <;> norm_num

end
end Short2755.Primary.RootGame.Alias29.Contacts.Masks

namespace Short2755.Primary.RootGame.Moment
noncomputable section

theorem feeZero (x : ℚ) (hx : 0 ≤ x) : fee 0 x = x := by
  unfold fee cut
  rw [mul_zero, min_eq_right hx]
  simp

/-- `fee b` is nondecreasing on `[0, ∞)`. -/
theorem feeMono {b x y : ℚ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) : fee b x ≤ fee b y := by
  rcases hb.eq_or_lt with e|hb
  · subst e
    rw [feeZero x hx, feeZero y (hx.trans hxy)]
    exact hxy
  unfold fee cut
  have h4 : 0 < 4*b := by linarith
  by_cases a : x ≤ 2*b
  · by_cases c : y ≤ 2*b
    · rw [min_eq_left a, min_eq_left c]
      have : x^2 ≤ y^2 := by nlinarith
      have : x^2/(4*b) ≤ y^2/(4*b) := div_le_div_of_nonneg_right this h4.le
      linarith
    · push Not at c
      rw [min_eq_left a, min_eq_right c.le]
      have e : (2*b)^2/(4*b) = b := by field_simp; ring
      have : x^2 ≤ (2*b)^2 := by nlinarith
      have : x^2/(4*b) ≤ (2*b)^2/(4*b) := div_le_div_of_nonneg_right this h4.le
      linarith
  · push Not at a
    have c : 2*b < y := lt_of_lt_of_le a hxy
    rw [min_eq_right a.le, min_eq_right c.le]
    linarith

/-- On `[0, 1]`, `fee b x ≤ x · fee b 1` (convexity with `fee b 0 = 0`). -/
theorem feeLinear {b x : ℚ} (hb : 0 ≤ b) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    fee b x ≤ x * fee b 1 := by
  rcases hb.eq_or_lt with e|hb
  · subst e
    rw [feeZero x hx, feeZero 1 (by norm_num)]
    linarith
  unfold fee cut
  have h4 : 0 < 4*b := by linarith
  by_cases a : 1 ≤ 2*b
  · have ax : x ≤ 2*b := h1.trans a
    rw [min_eq_left ax, min_eq_left a]
    have : x^2 ≤ x := by nlinarith
    have : x^2/(4*b) ≤ x/(4*b) := div_le_div_of_nonneg_right this h4.le
    have e : x * (1 - 1 + 1^2/(4*b)) = x/(4*b) := by ring
    linarith
  · push Not at a
    rw [min_eq_right a.le]
    have e1 : (1:ℚ) - 2*b + (2*b)^2/(4*b) = 1 - b := by field_simp; ring
    rw [e1]
    by_cases ax : x ≤ 2*b
    · rw [min_eq_left ax]
      have : x^2 ≤ x*(2*b) := by nlinarith
      have : x^2/(4*b) ≤ x*(2*b)/(4*b) := div_le_div_of_nonneg_right this h4.le
      have e2 : x*(2*b)/(4*b) = x/2 := by field_simp; ring
      nlinarith
    · push Not at ax
      rw [min_eq_right ax.le]
      have e2 : (2*b)^2/(4*b) = b := by field_simp; ring
      nlinarith

theorem feeNonneg {b x : ℚ} (hb : 0 ≤ b) (hx : 0 ≤ x) : 0 ≤ fee b x := by
  have := feeMono hb le_rfl hx
  have z : fee b 0 = 0 := by unfold fee cut; rw [min_eq_left (by linarith)]; simp
  linarith

end
end Short2755.Primary.RootGame.Moment

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
open scoped Classical
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

/-! ### Dropping inert helpers -/

theorem sumRestrict {H' A I : Type} [Fintype H'] [DecidableEq H'] [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype I] [DecidableEq I] (ι : A → H') (hι : Function.Injective ι)
    (μ : H' → I → ℚ) (G : (A → I) → ℚ) (hsum : ∀ h, (∀ a, ι a ≠ h) → ∑ i, μ h i = 1) :
    (∑ t : H' → I, (∏ h, μ h (t h)) * G (fun a => t (ι a))) =
      ∑ u : A → I, (∏ a, μ (ι a) (u a)) * G u := by
  have step1 (t : H' → I) : G (fun a => t (ι a)) =
      ∑ u : A → I, (∏ a, if t (ι a) = u a then (1:ℚ) else 0) * G u := by
    rw [Fintype.sum_eq_single (fun a => t (ι a))]
    · simp
    · intro u hu
      obtain ⟨a, ha⟩ : ∃ a, t (ι a) ≠ u a := by
        by_contra hc
        push Not at hc
        exact hu (funext fun a => (hc a).symm)
      rw [prod_eq_zero (mem_univ a) (if_neg ha), zero_mul]
  let e (u : A → I) (h : H') (i : I) : ℚ :=
    if h ∈ univ.image ι then (if i = u (Function.invFun ι h) then 1 else 0) else 1
  have inv (a : A) : Function.invFun ι (ι a) = a := Function.leftInverse_invFun hι a
  have step2 (t : H' → I) (u : A → I) :
      (∏ a, if t (ι a) = u a then (1:ℚ) else 0) = ∏ h, e u h (t h) := by
    simp only [e]
    rw [Fintype.prod_extend_by_one, prod_image (fun a _ b _ hab => hι hab)]
    exact prod_congr rfl fun a _ => by rw [inv a]
  have step3 (u : A → I) :
      (∑ t : H' → I, (∏ h, μ h (t h)) * ∏ h, e u h (t h)) = ∏ a, μ (ι a) (u a) := by
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun h i => μ h i * e u h i)]
    have hh (h : H') : (∑ i, μ h i * e u h i) =
        if h ∈ univ.image ι then μ h (u (Function.invFun ι h)) else 1 := by
      by_cases m : h ∈ univ.image ι
      · simp only [e, if_pos m, mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq']
        simp
      · simp only [e, if_neg m, mul_one]
        exact hsum h (fun a ha => m (mem_image.mpr ⟨a, mem_univ _, ha⟩))
    rw [prod_congr rfl fun h _ => hh h, Fintype.prod_extend_by_one,
      prod_image (fun a _ b _ hab => hι hab)]
    exact prod_congr rfl fun a _ => by rw [inv a]
  calc (∑ t : H' → I, (∏ h, μ h (t h)) * G (fun a => t (ι a)))
      = ∑ t : H' → I, ∑ u : A → I, (∏ h, μ h (t h)) *
          ((∏ a, if t (ι a) = u a then (1:ℚ) else 0) * G u) := by
        refine sum_congr rfl fun t _ => ?_
        rw [step1 t, mul_sum]
    _ = ∑ u : A → I, (∑ t : H' → I, (∏ h, μ h (t h)) * ∏ h, e u h (t h)) * G u := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [step2 t u]
        ring
    _ = _ := sum_congr rfl fun u _ => by rw [step3 u]

/-- Helpers at site 1 cannot supply a guard of an end at site 0. -/
theorem passInert {H' A : Type} [Fintype H'] [Fintype A] (ι : A → H')
    (t : H' → Site × Column) (ht : ∀ h, (∀ a, ι a ≠ h) → (t h).1 = 1) :
    Masks.pass uniform (realize 0) (fun h => decode h (t h)) =
      Masks.pass uniform (realize 0) (fun a => decode a (t (ι a))) := by
  unfold Masks.pass
  refine sum_congr rfl fun j _ => ?_
  refine congrArg (uniform j * ·) ?_
  unfold Masks.ind
  refine if_congr ?_ rfl rfl
  rw [Masks.splitGuard, Masks.splitGuard]
  refine forall_congr' fun i => ⟨?_, ?_⟩
  · rintro ⟨h, sup⟩
    rcases Classical.em (∃ a, ι a = h) with hr | hr
    · obtain ⟨a, rfl⟩ := hr
      exact ⟨a, sup⟩
    · push Not at hr
      exfalso
      have tch : Touches (t h).1 0 := affectsTouch (Masks.suppliesAffects sup)
      have sp : Support (((t h).1.val : ℤ) - (0:Site).val) := touchSupport tch
      rw [ht h hr] at sp
      have m := loc (by decide : (1:Site) ≠ 0) sp
      exact (regionEnd 0).2 (by rwa [zero_add])
  · rintro ⟨a, sup⟩
    exact ⟨ι a, sup⟩

theorem averageInert {H' A : Type} [Fintype H'] [DecidableEq H'] [Fintype A] [DecidableEq A]
    [Nonempty A] (ι : A → H') (hι : Function.Injective ι) (μ : H' → Site × Column → ℚ)
    (Φ : ℚ → ℚ) (hsum : ∀ h, (∀ a, ι a ≠ h) → ∑ i, μ h i = 1)
    (hinert : ∀ h, (∀ a, ι a ≠ h) → ∀ i, μ h i ≠ 0 → i.1 = 1) :
    Masks.average μ decode (fun g => Φ (Masks.pass uniform (realize 0) g)) =
      Masks.average (fun a => μ (ι a)) decode
        (fun g => Φ (Masks.pass uniform (realize 0) g)) := by
  unfold Masks.average
  refine Eq.trans ?_ (sumRestrict ι hι μ
    (fun u => Φ (Masks.pass uniform (realize 0) (fun a => decode a (u a)))) hsum)
  refine sum_congr rfl fun t _ => ?_
  by_cases z : ∏ h, μ h (t h) = 0
  · rw [z, zero_mul, zero_mul]
  · have ht : ∀ h, (∀ a, ι a ≠ h) → (t h).1 = 1 := fun h hr =>
      hinert h hr (t h) (fun e => z (prod_eq_zero (mem_univ h) e))
    beta_reduce
    rw [passInert ι t ht]

/-! ### The subset expansion over `K ⊕ H` -/

section Expand
variable {K H : Type} [Fintype K] [Fintype H] [DecidableEq K] [DecidableEq H]

def sideOn (s : Finset H) (h : H) : ℚ := if h ∈ s then 1 else 0

/-- The law with exactly the side helpers in `s` arriving. -/
def condLaw (s : Finset H) : K ⊕ H → Site → ℚ :=
  fun j => fill 0 (centered K H j) (edge K (sideOn s) j)

theorem fillSplit (q : ℚ) (t : Site) :
    fill 0 0 (q/6) t = q * fill 0 0 (1/6) t + (1 - q) * fill 0 0 (0/6) t := by
  unfold fill
  split_ifs <;> ring

theorem expandAverage (p : H → ℚ) (F : (K ⊕ H → End) → ℚ) :
    Masks.average (draws (fun j => fill 0 (centered K H j) (edge K p j))) decode F =
      ∑ s ∈ (univ : Finset H).powerset, chooseMass p s *
        Masks.average (draws (condLaw (K:=K) s)) decode F := by
  unfold Masks.average
  have pt (t : K ⊕ H → Site × Column) :
      (∏ j, draws (fun j => fill 0 (centered K H j) (edge K p j)) j (t j)) =
        ∑ s ∈ (univ : Finset H).powerset, chooseMass p s *
          ∏ j, draws (condLaw (K:=K) s) j (t j) := by
    rw [Fintype.prod_sum_type]
    simp_rw [Fintype.prod_sum_type]
    have side (h : H) : draws (fun j => fill 0 (centered K H j) (edge K p j)) (Sum.inr h) (t (Sum.inr h)) =
        p h * draws (condLaw (K:=K) {h}) (Sum.inr h) (t (Sum.inr h)) +
        (1 - p h) * draws (condLaw (K:=K) ∅) (Sum.inr h) (t (Sum.inr h)) := by
      simp only [draws, perColumn, condLaw, centered, edge, sideOn, Sum.elim_inr,
        mem_singleton, if_true, notMem_empty, if_false]
      rw [fillSplit (p h)]
      ring
    have cond (s : Finset H) (h : H) : draws (condLaw (K:=K) s) (Sum.inr h) (t (Sum.inr h)) =
        if h ∈ s then draws (condLaw (K:=K) {h}) (Sum.inr h) (t (Sum.inr h))
        else draws (condLaw (K:=K) ∅) (Sum.inr h) (t (Sum.inr h)) := by
      simp only [draws, perColumn, condLaw, centered, edge, sideOn, Sum.elim_inr,
        mem_singleton, if_true, notMem_empty, if_false]
      split_ifs <;> rfl
    have ctr (s : Finset H) (k : K) : draws (condLaw (K:=K) s) (Sum.inl k) (t (Sum.inl k)) =
        draws (fun j => fill 0 (centered K H j) (edge K p j)) (Sum.inl k) (t (Sum.inl k)) := by
      simp only [draws, perColumn, condLaw, centered, edge, Sum.elim_inl]
    simp_rw [side, ctr]
    rw [prod_add, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    simp_rw [cond s]
    rw [prod_ite, filter_mem_eq_inter, univ_inter]
    have e2 : univ.filter (fun h => h ∉ s) = univ \ s := by ext; simp
    rw [e2, chooseMass, prod_mul_distrib, prod_mul_distrib]
    ring
  simp_rw [pt, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  ring

theorem chooseOn (s s' : Finset H) :
    chooseMass (sideOn s) s' = if s' = s then 1 else 0 := by
  unfold chooseMass sideOn
  split_ifs with e
  · subst e
    have a : (∏ h ∈ s', (if h ∈ s' then (1:ℚ) else 0)) = 1 := prod_eq_one fun h hh => if_pos hh
    have b : (∏ h ∈ univ \ s', (1 - if h ∈ s' then (1:ℚ) else 0)) = 1 :=
      prod_eq_one fun h hh => by rw [if_neg (mem_sdiff.mp hh).2, sub_zero]
    rw [a, b, one_mul]
  · by_cases c : s' ⊆ s
    · have : ¬ s ⊆ s' := fun d => e (Subset.antisymm c d)
      obtain ⟨h, hs, hn⟩ := not_subset.mp this
      rw [prod_eq_zero (s := univ \ s') (i := h) (mem_sdiff.mpr ⟨mem_univ _, hn⟩) (by simp [hs]),
        mul_zero]
    · obtain ⟨h, hs, hn⟩ := not_subset.mp c
      rw [prod_eq_zero (s := s') (i := h) hs (by simp [hn]), zero_mul]

/-- The first moment of the conditional law is `firstCond`. -/
theorem condFirst (s : Finset H) :
    moment 0 (condLaw (K:=K) s) 1 = firstCond (Fintype.card K) s.card := by
  rw [firstFlat 0 (condLaw (K:=K) s) (edge K (sideOn s)) (fun j => fillFlat 0 _ _)]
  have c : (fun j => condLaw (K:=K) s j 0) = centered K H := by
    funext j; exact fillCenter 0 _ _
  rw [c, onePack 0, activeFirst (sideOn s)]
  simp_rw [chooseOn s]
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', if_pos (mem_powerset.mpr (subset_univ _))]

omit [Fintype K] [Fintype H] [DecidableEq K] in
theorem condNonneg (s : Finset H) (j : K ⊕ H) (t : Site) : 0 ≤ condLaw (K:=K) s j t := by
  cases j with
  | inl k =>
    simp only [condLaw, centered, edge, Sum.elim_inl]
    unfold fill
    split_ifs <;> norm_num
  | inr h =>
    simp only [condLaw, centered, edge, Sum.elim_inr, sideOn]
    unfold fill
    split_ifs <;> norm_num

/-- Away from the three histogram cells: `fee θ X ≤ X · fee θ 1` and `firstUpper`. -/
theorem condFeeLinear (s : Finset H) {θ : ℚ} (hθ : 0 ≤ θ) :
    Masks.average (draws (condLaw (K:=K) s)) decode
      (fun g => Moment.fee θ (Masks.pass uniform (realize 0) g)) ≤
    firstCell (Fintype.card K) (min 4 s.card) * Moment.fee θ 1 := by
  have w (t : K ⊕ H → Site × Column) : 0 ≤ ∏ j, draws (condLaw (K:=K) s) j (t j) :=
    prod_nonneg fun j _ => div_nonneg (condNonneg s j _) (Nat.cast_nonneg _)
  have f1 : 0 ≤ Moment.fee θ 1 := Moment.feeNonneg hθ (by norm_num)
  have lin : Masks.average (draws (condLaw (K:=K) s)) decode
      (fun g => Moment.fee θ (Masks.pass uniform (realize 0) g)) ≤
      Moment.fee θ 1 * moment 0 (condLaw (K:=K) s) 1 := by
    unfold moment Masks.average
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have x0 : 0 ≤ Masks.pass uniform (realize 0) (fun h => decode h (t h)) := fractionPos 0 t
    have x1 : Masks.pass uniform (realize 0) (fun h => decode h (t h)) ≤ 1 := fractionLe 0 t
    have hf := Moment.feeLinear hθ x0 x1
    calc (∏ j, draws (condLaw (K:=K) s) j (t j)) *
          Moment.fee θ (Masks.pass uniform (realize 0) (fun h => decode h (t h)))
        ≤ (∏ j, draws (condLaw (K:=K) s) j (t j)) *
          (Masks.pass uniform (realize 0) (fun h => decode h (t h)) * Moment.fee θ 1) :=
          mul_le_mul_of_nonneg_left hf (w t)
      _ = _ := by beta_reduce; rw [pow_one]; ring
  rw [condFirst] at lin
  refine lin.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (firstUpper _ _) f1

theorem inertFill (t : Site) (h : fill 0 0 (0/6) t ≠ 0) : t = 1 := by
  by_contra c
  apply h
  have c' : t ≠ 0+1 := by rwa [zero_add]
  unfold fill
  simp [c]

omit [Fintype K] [Fintype H] [DecidableEq K] in
theorem condInert (s : Finset H) (h : H) (hs : h ∉ s) :
    condLaw (K:=K) s (Sum.inr h) = fill 0 0 (0/6) := by
  simp only [condLaw, centered, edge, Sum.elim_inr, sideOn, if_neg hs]

omit [Fintype K] [Fintype H] [DecidableEq K] in
theorem inertSum (s : Finset H) (j : K ⊕ H) :
    ∑ i, draws (condLaw (K:=K) s) j i = 1 :=
  (drawSum _).trans (fillSum _ _ _)

omit [Fintype K] [Fintype H] [DecidableEq K] in
theorem inertAt (s : Finset H) (h : H) (hs : h ∉ s) (i : Site × Column)
    (hi : draws (condLaw (K:=K) s) (Sum.inr h) i ≠ 0) : i.1 = 1 := by
  apply inertFill
  intro z
  apply hi
  unfold draws perColumn
  rw [condInert s h hs, z, zero_div]

theorem fill10 : fill 0 1 0 = fun t => if t = 0 then 1 else 0 := funext fixedFill

theorem condExact10 (hK : Fintype.card K = 1) (Φ : ℚ → ℚ) :
    Masks.average (draws (condLaw (K:=K) (∅ : Finset H))) decode
      (fun g => Φ (Masks.pass uniform (realize 0) g)) =
    (∑ x ∈ range 5, (FastPairs.hist10Count x : ℚ) * Φ ((x : ℚ)/1020)) / 1020 := by
  obtain ⟨k₀, hk⟩ := Fintype.card_eq_one_iff.mp hK
  let ι : Unit → K ⊕ H := fun _ => Sum.inl k₀
  have hι : Function.Injective ι := fun a b _ => Subsingleton.elim a b
  have nr (j : K ⊕ H) (hj : ∀ a, ι a ≠ j) : ∃ h, j = Sum.inr h := by
    cases j with
    | inl k => exact absurd (by rw [hk k]) (hj ())
    | inr h => exact ⟨h, rfl⟩
  rw [averageInert ι hι _ Φ (fun j _ => inertSum _ j) (fun j hj i hi => by
    obtain ⟨h, rfl⟩ := nr j hj
    exact inertAt _ h (notMem_empty h) i hi)]
  have e : (fun a => draws (condLaw (K:=K) (∅ : Finset H)) (ι a)) =
      draws (fun _ : Unit => fill 0 1 0) := by
    funext a
    simp only [draws, ι, condLaw, centered, edge, Sum.elim_inl]
  rw [e]
  exact FastPairs.cell10_law Φ

theorem condExact20 (hK : Fintype.card K = 2) (Φ : ℚ → ℚ) :
    Masks.average (draws (condLaw (K:=K) (∅ : Finset H))) decode
      (fun g => Φ (Masks.pass uniform (realize 0) g)) =
    (∑ x ∈ range 314, (FastPairs.hist20Count x : ℚ) * Φ ((x : ℚ)/1020)) / 1040400 := by
  let eK : Bool ≃ K := Fintype.equivOfCardEq (by rw [Fintype.card_bool, hK])
  let ι : Bool → K ⊕ H := fun b => Sum.inl (eK b)
  have hι : Function.Injective ι := fun a b e => eK.injective (Sum.inl_injective e)
  have nr (j : K ⊕ H) (hj : ∀ a, ι a ≠ j) : ∃ h, j = Sum.inr h := by
    cases j with
    | inl k => exact absurd (by simp [ι]) (hj (eK.symm k))
    | inr h => exact ⟨h, rfl⟩
  rw [averageInert ι hι _ Φ (fun j _ => inertSum _ j) (fun j hj i hi => by
    obtain ⟨h, rfl⟩ := nr j hj
    exact inertAt _ h (notMem_empty h) i hi)]
  have e : (fun a => draws (condLaw (K:=K) (∅ : Finset H)) (ι a)) = draws (posPair false) := by
    funext a
    simp [draws, ι, condLaw, centered, edge, posPair, alphaPair, pPair]
  rw [e]
  exact FastPairs.cell20_law Φ

theorem condExact11 (hK : Fintype.card K = 1) (h₀ : H) (Φ : ℚ → ℚ) :
    Masks.average (draws (condLaw (K:=K) ({h₀} : Finset H))) decode
      (fun g => Φ (Masks.pass uniform (realize 0) g)) =
    (∑ x ∈ range 314, (FastPairs.hist11Count x : ℚ) * Φ ((x : ℚ)/1020)) / 6242400 := by
  obtain ⟨k₀, hk⟩ := Fintype.card_eq_one_iff.mp hK
  let ι : Bool → K ⊕ H := fun b => if b then Sum.inr h₀ else Sum.inl k₀
  have hι : Function.Injective ι := by
    intro a b e
    cases a <;> cases b <;> simp_all [ι]
  have nr (j : K ⊕ H) (hj : ∀ a, ι a ≠ j) : ∃ h, j = Sum.inr h ∧ h ≠ h₀ := by
    cases j with
    | inl k => exact absurd (by simp [ι, hk k]) (hj false)
    | inr h =>
      refine ⟨h, rfl, fun e => hj true ?_⟩
      simp [ι, e]
  rw [averageInert ι hι _ Φ (fun j _ => inertSum _ j) (fun j hj i hi => by
    obtain ⟨h, rfl, ne⟩ := nr j hj
    exact inertAt _ h (by simpa using ne) i hi)]
  have e : (fun a => draws (condLaw (K:=K) ({h₀} : Finset H)) (ι a)) = draws (posPair true) := by
    funext a
    cases a
    · simp only [draws, ι, condLaw, centered, edge, Sum.elim_inl, posPair, alphaPair, pPair,
        Bool.true_and, Bool.false_eq_true, if_false]
    · simp only [draws, ι, condLaw, centered, edge, Sum.elim_inr, sideOn, mem_singleton,
        if_true, posPair, alphaPair, pPair, Bool.and_self]
  rw [e]
  exact FastPairs.cell11_law Φ

/-- The guard fee of one conditional cell: the histogram law for `(1, 0)`, `(2, 0)`, `(1, 1)`,
and `firstCell k t · fee θ 1` elsewhere. -/
def cellGuardFee (k t : ℕ) (θ : ℚ) : ℚ :=
  if k = 1 ∧ t = 0 then
    (∑ x ∈ range 5, (FastPairs.hist10Count x : ℚ) * Moment.fee θ ((x : ℚ)/1020)) / 1020
  else if k = 2 ∧ t = 0 then
    (∑ x ∈ range 314, (FastPairs.hist20Count x : ℚ) * Moment.fee θ ((x : ℚ)/1020)) / 1040400
  else if k = 1 ∧ t = 1 then
    (∑ x ∈ range 314, (FastPairs.hist11Count x : ℚ) * Moment.fee θ ((x : ℚ)/1020)) / 6242400
  else firstCell k t * Moment.fee θ 1

theorem condFeeBound (s : Finset H) {θ : ℚ} (hθ : 0 ≤ θ) :
    Masks.average (draws (condLaw (K:=K) s)) decode
      (fun g => Moment.fee θ (Masks.pass uniform (realize 0) g)) ≤
    cellGuardFee (Fintype.card K) (min 4 s.card) θ := by
  unfold cellGuardFee
  split_ifs with h1 h2 h3
  · have z : s = ∅ := card_eq_zero.mp (by omega)
    subst z
    exact le_of_eq (condExact10 h1.1 _)
  · have z : s = ∅ := card_eq_zero.mp (by omega)
    subst z
    exact le_of_eq (condExact20 h2.1 _)
  · obtain ⟨h₀, rfl⟩ := card_eq_one.mp (by omega : s.card = 1)
    exact le_of_eq (condExact11 h3.1 h₀ _)
  · exact condFeeLinear s hθ

/-- The guard fee of `K` centered helpers and side helpers arriving with probabilities `p`,
at any target site `x`: the subset convolution of `cellGuardFee`. -/
theorem feeConv (x : Site) (p : H → ℚ) (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1) {θ : ℚ} (hθ : 0 ≤ θ) :
    Masks.average (draws (fun j => fill x (centered K H j) (edge K p j))) decode
      (fun g => Moment.fee θ (Masks.pass uniform (realize x) g)) ≤
    ∑ s ∈ (univ : Finset H).powerset, chooseMass p s *
      cellGuardFee (Fintype.card K) (min 4 s.card) θ := by
  have e : (fun j => fill x (centered K H j) (edge K p j)) =
      (fun j t => (fun j => fill 0 (centered K H j) (edge K p j)) j (t - x)) := by
    funext j t
    exact fillShift x _ _ t
  rw [e, translate x _ _, expandAverage p]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (condFeeBound s hθ) (choosePos p hp s)

/-- The same, as the `Saturate.run` convolution over the arrival probabilities. -/
theorem feeConvRun (x : Site) (p : H → ℚ) (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1) {θ : ℚ} (hθ : 0 ≤ θ) :
    Masks.average (draws (fun j => fill x (centered K H j) (edge K p j))) decode
      (fun g => Moment.fee θ (Masks.pass uniform (realize x) g)) ≤
    Saturate.run (fun t => cellGuardFee (Fintype.card K) t θ) (univ.toList.map p) 0 :=
  (feeConv x p hp hθ).trans (le_of_eq (by
    unfold chooseMass
    exact Saturate.atZero p (fun t => cellGuardFee (Fintype.card K) t θ)))

end Expand

/-- `dominates` for any nondecreasing `Φ`: per-helper `Bounds` replace each law by its `fill`. -/
theorem feeDominates {H : Type} [Fintype H] [DecidableEq H] (x : Site) (w : H → Site → ℚ)
    (a p : H → ℚ) (b : ∀ h, Bounds x (w h) (a h) (p h)) (Φ : ℚ → ℚ)
    (hΦ : ∀ u v, 0 ≤ u → u ≤ v → Φ u ≤ Φ v) :
    Masks.average (draws w) decode (fun g => Φ (Masks.pass uniform (realize x) g)) ≤
    Masks.average (draws (fun h => fill x (a h) (p h))) decode
      (fun g => Φ (Masks.pass uniform (realize x) g)) := by
  apply Masks.replacementMono _ _ _ _ _ Φ hΦ
  · intro _;norm_num [uniform]
  · intro h i;exact div_nonneg ((b h).pos i.1) (Nat.cast_nonneg _)
  · intro h i;exact div_nonneg (fillPositive (b h) i.1) (Nat.cast_nonneg _)
  · intro h
    unfold draws
    rw [drawSum,drawSum,(b h).total,fillSum]
  · intro h i t hit
    have supp : Support ((i.1.val : ℤ)-x.val) := touchSupport (affectsTouch hit)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    change w h i.1 ≤ fill x (a h) (p h) i.1
    by_cases eq : i.1=x
    · rw [eq,fillCenter]; exact (b h).center
    · rw [(fillFlat x (a h) (p h)).2 i.1 eq supp]
      exact (b h).other _ (loc eq supp)

end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
