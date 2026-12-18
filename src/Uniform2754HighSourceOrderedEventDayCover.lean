import Uniform2754HighSourceOrderedEventFinal
import Uniform2754HighSourceOrderedEventBox
import Uniform2754HighSourceOrderedPin
/-!
The day-coverage identity (statement by the leader, moved into the chain by amine-s1).  UNTESTED here (not built by me); no `sorry`; the geometric leaves are hypotheses.

Links the real high-source block event (every required block day is `Event.valid`) to the bucket
integrand `GfunP` that `bucketLawP_of_box` (EventBox, 8c153551b, hypothesis `hPb`) consumes.

* `outU` : the helper readout `(Direct bits of the four block days, stB end status at day 4)`.
* `BlockValid` : the cost's block event, `∀ d ∈ Rd, Event.valid k b x (t0 + d)` (the block slice of `suffix`).
* `ConeCounted` : the deterministic cone fact in the exact form used: a valid day with no Direct helper has
  at least two helpers whose END status is pinned for that day.
* `dayCover_pointwise` / `dayCover` / `dayCover_prob` / `dayCover_hPb` : the identity is an INEQUALITY
  (real event ⊆ GfunP event); proved here from `ConeCounted` (no sorry in these).
* `coneCounted_of_leaves` : `ConeCounted` from `cone_two_helpers` + pins inside the block (`TwoPins`) and
  `pin_recorded` (both hypotheses); proved here from them.
* `dayCover_split` : the unconditional form (from `pin_recorded` only): real ≤ GfunP term + late-only term.
* `LatePinLeaf` : the open geometric leaf, a hypothesis (no `sorry`): `cone_two_helpers` read on a late-only day.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

/-- Uniform helper readout: Direct bit of each block day, and the b-process end status at day 4
(`c` on site, `x` departed, `p l` pinned, else `b`).  For a helper on the target's site at `t0`
the status agrees with `hist`'s (`c`/`x`). -/
def outU (y : Ticket) : RE :=
  ⟨fun d => decide (resolves k x y (t0 + d.val)), stB k x t0 PS y 4⟩

/-- The block slice of the cost event (`suffix`, `Triple.lean:12`, restricted to the block days `Rd`). -/
def BlockValid {q : ℕ} (Rd : Finset (Fin 4)) (b : Bucket q) : Prop :=
  ∀ d ∈ Rd, Event.valid k b x (t0 + d.val)

/-- The cone fact in the form the integrand counts it. -/
def ConeCounted {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (H : Fin q → Ticket → Prop) :
    Prop :=
  ∀ b : Bucket q, history H b → ∀ d ∈ Rd, Event.valid k b x (t0 + d.val) →
    (∀ i, ¬ resolves k x (b i) (t0 + d.val)) →
    2 ≤ pinN pd (fun i => (outU k x t0 PS (b i)).e) d

/-- Pointwise containment: the real block event lies inside the `GfunP` resolved event. -/
theorem dayCover_pointwise {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (hcone : ConeCounted k x t0 PS Rd pd H) (zc : RE)
    (b : Bucket q) (hb : history H b) (hE : BlockValid k x t0 Rd b) :
    resolvedEvent (Rd.filter (fun d => ¬ 2 ≤ pinN pd (fun i => (outU k x t0 PS (b i)).e) d))
      (fun o => (Option.elim o zc (fun i => outU k x t0 PS (b i))).r) := by
  intro d hd
  obtain ⟨hdR, hlt⟩ := Finset.mem_filter.mp hd
  by_contra hno
  apply hlt
  refine hcone b hb d hdR (hE d hdR) fun i hi => hno ⟨some i, ?_⟩
  simpa [outU] using hi

/-- **Day-coverage identity, expectation form** (any `F ≥ 0` of the end statuses). -/
theorem dayCover {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (hF0 : ∀ e, 0 ≤ F e) (H : Fin q → Ticket → Prop)
    (hcone : ConeCounted k x t0 PS Rd pd H) (zc : RE) :
    avg (fun b : Bucket q => Masks.ind (history H b ∧ BlockValid k x t0 Rd b) *
        F (fun i => (outU k x t0 PS (b i)).e)) ≤
      avg (fun b : Bucket q => Masks.ind (history H b) *
        GfunP Rd pd F (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i)))) := by
  classical
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : history H b
  · by_cases hE : BlockValid k x t0 Rd b
    · have hr := dayCover_pointwise k x t0 PS Rd pd H hcone zc b hb hE
      have hG : GfunP Rd pd F (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i))) =
          F (fun i => (outU k x t0 PS (b i)).e) := by
        unfold GfunP Gfun
        split_ifs with h
        · exact one_mul _
        · exact absurd hr h
      rw [hG]
      simp only [Masks.ind, if_pos (And.intro hb hE), if_pos hb]
      exact le_rfl
    · simp only [Masks.ind, if_neg (fun h : history H b ∧ _ => hE h.2), zero_mul, if_pos hb, one_mul]
      exact GfunP_nonneg Rd pd F hF0 _
  · simp only [Masks.ind, if_neg (fun h : history H b ∧ _ => hb h.1), if_neg hb, zero_mul]
    exact le_rfl

/-- **Probability form** (`F ≡ 1`). -/
theorem dayCover_prob {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (hcone : ConeCounted k x t0 PS Rd pd H) (zc : RE) :
    probability (fun b : Bucket q => history H b ∧ BlockValid k x t0 Rd b) ≤
      avg (fun b : Bucket q => Masks.ind (history H b) *
        GfunP Rd pd (fun _ => (1 : ℚ)) (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i)))) := by
  have h := dayCover k x t0 PS Rd pd (fun _ => (1 : ℚ)) (fun _ => zero_le_one) H hcone zc
  simp only [mul_one] at h
  exact h

/-- The `hPb` of `bucketLawP_of_box`, with `Pb` the conditional bucket value, and the real conditional
block probability below it.  Feeds `eventBlockDominance` (`h1`) and gives `P_real ≤ Pb ≤ kerEvalP`. -/
theorem dayCover_hPb {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (hF0 : ∀ e, 0 ≤ F e) (H : Fin q → Ticket → Prop)
    (hcone : ConeCounted k x t0 PS Rd pd H) (zc : RE) (hPos : ∀ i, 0 < probability (H i)) :
    let Pb := avg (fun b : Bucket q => Masks.ind (history H b) *
        GfunP Rd pd F (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i)))) /
        ∏ i, probability (H i)
    (Pb * ∏ i, probability (H i) =
      avg (fun b : Bucket q => Masks.ind (history H b) *
        GfunP Rd pd F (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i))))) ∧
    avg (fun b : Bucket q => Masks.ind (history H b ∧ BlockValid k x t0 Rd b) *
        F (fun i => (outU k x t0 PS (b i)).e)) / ∏ i, probability (H i) ≤ Pb := by
  intro Pb
  have hne : (∏ i, probability (H i)) ≠ 0 := (Finset.prod_pos fun i _ => hPos i).ne'
  refine ⟨div_mul_cancel₀ _ hne, ?_⟩
  exact div_le_div_of_nonneg_right (dayCover k x t0 PS Rd pd F hF0 H hcone zc)
    (Finset.prod_pos fun i _ => hPos i).le

/-! ### Reduction of `ConeCounted` to the geometric leaves -/

/-- `TwoPins Pin Rd H`: `cone_two_helpers` (OrderedChain.md) with both pin dates INSIDE the block:
a valid day with no Direct helper has two distinct helpers that are `Pin d`
(`Pin d y` := `y` sits at a cone node of day `t0 + d` at some date `s`, `t0 + d < s ≤ t0 + 4`). -/
def TwoPins {q : ℕ} (Pin : Fin 4 → Ticket → Prop) (Rd : Finset (Fin 4)) (H : Fin q → Ticket → Prop) :
    Prop :=
  ∀ b : Bucket q, history H b → ∀ d ∈ Rd, Event.valid k b x (t0 + d.val) →
    (∀ i, ¬ resolves k x (b i) (t0 + d.val)) → ∃ i j, i ≠ j ∧ Pin d (b i) ∧ Pin d (b j)

/-- `pin_recorded`: an in-block pin for day `d` survives into the end status as a label serving `d`. -/
def PinRecorded {q : ℕ} (Pin : Fin 4 → Ticket → Prop) (pd : Fin 4 → Finset (Fin 4))
    (H : Fin q → Ticket → Prop) : Prop :=
  ∀ i d y, H i y → Pin d y → d ∈ pinSet pd (stB k x t0 PS y 4)

theorem coneCounted_of_leaves {q : ℕ} (Pin : Fin 4 → Ticket → Prop) (Rd : Finset (Fin 4))
    (pd : Fin 4 → Finset (Fin 4)) (H : Fin q → Ticket → Prop)
    (h2 : TwoPins k x t0 Pin Rd H) (hrec : PinRecorded k x t0 PS Pin pd H) :
    ConeCounted k x t0 PS Rd pd H := by
  classical
  intro b hb d hd hv hnd
  obtain ⟨i, j, hij, hi, hj⟩ := h2 b hb d hd hv hnd
  have ei := hrec i d (b i) (hb i) hi
  have ej := hrec j d (b j) (hb j) hj
  unfold pinN
  calc 2 = ∑ l ∈ ({i, j} : Finset (Fin q)),
        (if d ∈ pinSet pd (outU k x t0 PS (b l)).e then 1 else 0) := by
        rw [Finset.sum_pair hij]
        simp [outU, ei, ej]
    _ ≤ ∑ l, (if d ∈ pinSet pd (outU k x t0 PS (b l)).e then 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-! ### Late pins: the split form that holds without restricting pin dates -/

/-- A helper touches the cone of date `t` at date `s` (cone node visited, or Sent into, per `ConeNode`
of OrderedChain.md).  Abstract here; supplied by rabatelr-1. -/
abbrev ConeAt := ℕ → ℕ → Ticket → Prop

/-- In-block pin for block day `d`: a cone touch of day `t0 + d` at a date inside the block. -/
def InPin (CA : ConeAt) (d : Fin 4) (y : Ticket) : Prop :=
  ∃ s, t0 + d.val < s ∧ s ≤ t0 + 4 ∧ CA (t0 + d.val) s y

/-- A day that is valid, has no Direct helper, and has no two distinct in-block pins. -/
def LateOnly {q : ℕ} (CA : ConeAt) (d : Fin 4) (b : Bucket q) : Prop :=
  Event.valid k b x (t0 + d.val) ∧ (∀ i, ¬ resolves k x (b i) (t0 + d.val)) ∧
    ¬ ∃ i j, i ≠ j ∧ InPin t0 CA d (b i) ∧ InPin t0 CA d (b j)

/-- **Day-coverage identity, split form.**  Proved from `pin_recorded` alone: the real block event is
inside the `GfunP` event except on late-only days, which are charged separately. -/
theorem dayCover_split {q : ℕ} (CA : ConeAt) (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (hF0 : ∀ e, 0 ≤ F e) (H : Fin q → Ticket → Prop)
    (hrec : PinRecorded k x t0 PS (InPin t0 CA) pd H) (zc : RE) :
    avg (fun b : Bucket q => Masks.ind (history H b ∧ BlockValid k x t0 Rd b) *
        F (fun i => (outU k x t0 PS (b i)).e)) ≤
      avg (fun b : Bucket q => Masks.ind (history H b) *
        GfunP Rd pd F (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i)))) +
      avg (fun b : Bucket q => Masks.ind (history H b ∧ ∃ d ∈ Rd, LateOnly k x t0 CA d b) *
        F (fun i => (outU k x t0 PS (b i)).e)) := by
  classical
  unfold avg
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hG0 := GfunP_nonneg Rd pd F hF0 (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i)))
  have hFb := hF0 (fun i => (outU k x t0 PS (b i)).e)
  by_cases hb : history H b
  · by_cases hL : ∃ d ∈ Rd, LateOnly k x t0 CA d b
    · simp only [Masks.ind, if_pos (And.intro hb hL), if_pos hb, one_mul]
      split_ifs <;> linarith
    · by_cases hE : BlockValid k x t0 Rd b
      · have hcone : ∀ d ∈ Rd, Event.valid k b x (t0 + d.val) →
            (∀ i, ¬ resolves k x (b i) (t0 + d.val)) →
            2 ≤ pinN pd (fun i => (outU k x t0 PS (b i)).e) d := by
          intro d hd hv hnd
          have hpair : ∃ i j, i ≠ j ∧ InPin t0 CA d (b i) ∧ InPin t0 CA d (b j) := by
            by_contra hn
            exact hL ⟨d, hd, hv, hnd, hn⟩
          obtain ⟨i, j, hij, hi, hj⟩ := hpair
          have ei := hrec i d (b i) (hb i) hi
          have ej := hrec j d (b j) (hb j) hj
          unfold pinN
          calc 2 = ∑ l ∈ ({i, j} : Finset (Fin q)),
                (if d ∈ pinSet pd (outU k x t0 PS (b l)).e then 1 else 0) := by
                rw [Finset.sum_pair hij]
                simp [outU, ei, ej]
            _ ≤ ∑ l, (if d ∈ pinSet pd (outU k x t0 PS (b l)).e then 1 else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.zero_le _)
        have hr : resolvedEvent (Rd.filter (fun d => ¬ 2 ≤ pinN pd (fun i => (outU k x t0 PS (b i)).e) d))
            (fun o => (Option.elim o zc (fun i => outU k x t0 PS (b i))).r) := by
          intro d hd
          obtain ⟨hdR, hlt⟩ := Finset.mem_filter.mp hd
          by_contra hno
          apply hlt
          refine hcone d hdR (hE d hdR) fun i hi => hno ⟨some i, ?_⟩
          simpa [outU] using hi
        have hG : GfunP Rd pd F (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i))) =
            F (fun i => (outU k x t0 PS (b i)).e) := by
          unfold GfunP Gfun
          split_ifs with h
          · exact one_mul _
          · exact absurd hr h
        rw [hG]
        simp only [Masks.ind, if_pos (And.intro hb hE), if_pos hb,
          if_neg (fun h : history H b ∧ _ => hL h.2)]
        linarith
      · simp only [Masks.ind, if_neg (fun h : history H b ∧ _ => hE h.2), if_pos hb,
          if_neg (fun h : history H b ∧ _ => hL h.2)]
        linarith
  · simp only [Masks.ind, if_neg (fun h : history H b ∧ _ => hb h.1), if_neg hb]
    linarith

/-- **Open leaf** (geometry, rabatelr-1): `cone_two_helpers` (OrderedChain.md) in the `ConeAt` form,
with the cone dates after the day.  A late-only day then has a cone touch AFTER the block
(`s > t0 + 4`) by one of two distinct helpers: the open-day obligation carried by the Window / tail reserve.
A hypothesis here; nothing in this file uses it. -/
def LatePinLeaf {q : ℕ} (CA : ConeAt) : Prop :=
  ∀ (d : Fin 4) (b : Bucket q), t0 + d.val < 44 → LateOnly k x t0 CA d b →
    ∃ i j si sj, i ≠ j ∧ t0 + d.val < si ∧ t0 + d.val < sj ∧
      CA (t0 + d.val) si (b i) ∧ CA (t0 + d.val) sj (b j) ∧ (t0 + 4 < si ∨ t0 + 4 < sj)

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
