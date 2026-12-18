import Uniform2754HighSourceOrderedBucket
import Uniform2754HighSourceConditional
import Alias29ExternalEvent
/-!
Event-level lemmas for the ordered-cell bound `blockDominance` (rabatelr-1, CH45).
Statements follow `Uniform2754HighSourceOrderedEventObligations.md` §2 (bramcohen-w1-CH24 0422f86e).
`aliasConditional` is in `Uniform2754HighSourceEventAlias.lean`, which keeps the `CensusRate` closure out of this file.
A box is written `Fin q → Ticket → Prop`, the unfolding of the abbreviation `Box q` (`Uniform2754HighSourceBoxes.lean:10`).

* `parentsOf s` : the sites with a child `s`, at most two (`parentsOf_card`), membership `mem_parentsOf`.
* `resolveSites` : a helper that resolves day `t` either stands on the target's sibling at `t+1`
  or stands at `t` on a parent of that sibling.
* `noResolveAndArrive` : a helper off the target's site cannot both resolve day `t` and arrive on the
  target's site at `t+1`.
* `bucket_factor` : the bucket average equals the sum over joint outcomes of the product of the
  per-index laws against `Gfun`, with the degenerate cover.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable (k : Fin 3) (x : Ticket) (t0 : ℕ)

/-- Real date of day `d` of the block that starts at `t0`. -/
def day (d : Fin 4) : ℕ := t0 + d.val

/-- The single-helper resolution of a day (the `Direct` reading of `Event.valid`). -/
def resolves (y : Ticket) (t : ℕ) : Prop :=
  (Event.path k y).site (t+1) = Sibling (Event.path k x) t ∨
    (Sibling (Event.path k y) t = Sibling (Event.path k x) t ∧ Event.digits x t ≤ Event.digits y t)

/-- The helper's resolution vector over the block. -/
def resVec (y : Ticket) : Res := fun d => decide (resolves k x y (day t0 d))

/-- Status of a helper on date `t`: companion on the target's site, otherwise background. -/
def statAt (y : Ticket) (t : ℕ) : St :=
  if (Event.path k y).site t = (Event.path k x).site t then St.c else St.b

/-- The helper's block outcome: resolution vector and end status. -/
def outRE (y : Ticket) : RE := ⟨resVec k x t0 y, statAt k x y (t0 + 4)⟩

/-- Unnormalised true law of one conditioned helper's outcome (total mass `probability Hi`). -/
def trueLawOf (Hi : Ticket → Prop) (z : RE) : ℚ :=
  probability (fun y => Hi y ∧ outRE k x t0 y = z)

/-- The laws of the cover (index `none`) and of the bucket's helpers (index `some i`). -/
def lawB {q : ℕ} (cov : RE → ℚ) (H : Fin q → Ticket → Prop) : Option (Fin q) → RE → ℚ
  | none => cov
  | some i => trueLawOf k x t0 (H i)

/-! ### (1) The parents of a site -/

/-- The sites with a child `s`. -/
def parentsOf (s : Site) : Finset Site := univ.filter (fun p => ∃ b, step p b = s)

theorem mem_parentsOf {p s : Site} : p ∈ parentsOf s ↔ ∃ b, step p b = s := by
  simp [parentsOf]

/-- The value of a step, as a definitional unfolding. -/
theorem step_val (s : Site) (b : Bool) : (step s b).val = (2 * s.val + b.toNat) % 2049 := rfl

theorem toNat_not_add (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl

/-- A step with a fixed direction determines its source. -/
theorem step_left_inj {p p' : Site} {b : Bool} (e : step p b = step p' b) : p = p' := by
  have q := Geometry.childInjective (eqChild _ _ _ _ e)
  unfold Geometry.same at q
  have := p.isLt
  have := p'.isLt
  apply Fin.ext
  omega

theorem step_decide {p s : Site} (h : ∃ b, step p b = s) :
    step p (decide (step p true = s)) = s := by
  obtain ⟨b, hb⟩ := h
  by_cases e : step p true = s
  · simp [e]
  · cases b
    · simpa [e] using hb
    · exact absurd hb e

/-- At most two sites have a given child. -/
theorem parentsOf_card (s : Site) : (parentsOf s).card ≤ 2 := by
  have h : (parentsOf s).card ≤ (univ : Finset Bool).card := by
    refine Finset.card_le_card_of_injOn (fun p => decide (step p true = s))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro p hp p' hp' e
    have a := step_decide (mem_parentsOf.1 (Finset.mem_coe.1 hp))
    have a' := step_decide (mem_parentsOf.1 (Finset.mem_coe.1 hp'))
    simp only at e
    rw [e] at a
    exact step_left_inj (a.trans a'.symm)
  simpa using h

/-! ### (2) Where a resolving helper stands -/

/-- The two site sets a single helper can resolve day `t` from. -/
theorem resolveSites (y : Ticket) (t : ℕ)
    (_hy : (Event.path k y).site t ≠ (Event.path k x).site t) :
    resolves k x y t →
      (Event.path k y).site (t+1) = Sibling (Event.path k x) t ∨
      (Event.path k y).site t ∈ parentsOf (Sibling (Event.path k x) t) := by
  rintro (h | ⟨h, -⟩)
  · exact Or.inl h
  · exact Or.inr (mem_parentsOf.2 ⟨_, h⟩)

/-! ### (3) No resolve and arrive on one day -/

/-- A helper off the target's site cannot both resolve and arrive on one day. -/
theorem noResolveAndArrive (y : Ticket) (t : ℕ)
    (hy : (Event.path k y).site t ≠ (Event.path k x).site t) :
    ¬ (resolves k x y t ∧ (Event.path k y).site (t+1) = (Event.path k x).site (t+1)) := by
  rintro ⟨h | ⟨h, -⟩, arr⟩
  · have e := arr.symm.trans h
    rw [(Event.path k x).follows t] at e
    exact stepDiff _ _ e
  · have a : step ((Event.path k y).site t) ((Event.path k y).dir t) =
        step ((Event.path k x).site t) ((Event.path k x).dir t) := by
      rw [← (Event.path k y).follows t, ← (Event.path k x).follows t]
      exact arr
    have p1 : Pair ((Event.path k x).site t)
        (step ((Event.path k y).site t) ((Event.path k y).dir t)) := by
      rw [a]
      exact pairStep _ _
    have p2 : Pair ((Event.path k x).site t)
        (step ((Event.path k y).site t) (!(Event.path k y).dir t)) := by
      have h' : step ((Event.path k y).site t) (!(Event.path k y).dir t) =
          step ((Event.path k x).site t) (!(Event.path k x).dir t) := h
      rw [h']
      exact pairStep _ _
    exact hy (pairParent p1 p2).symm

/-! ### (5) The bucket factorisation -/

theorem ind_and_eq (P : Prop) {α : Type} [DecidableEq α] (a b : α) :
    Masks.ind (P ∧ a = b) = Masks.ind P * (if a = b then 1 else 0) := by
  unfold Masks.ind
  by_cases h1 : P <;> by_cases h2 : a = b <;> simp [h1, h2]

theorem trueLawOf_eq (Hi : Ticket → Prop) (z : RE) :
    trueLawOf k x t0 Hi z =
      (∑ y, Masks.ind (Hi y) * (if outRE k x t0 y = z then 1 else 0)) / Fintype.card Ticket := by
  unfold trueLawOf probability avg
  rw [Finset.sum_congr rfl fun y _ => ind_and_eq (Hi y) (outRE k x t0 y) z]

theorem optSplit_symm_none {q : ℕ} (p : RE × (Fin q → RE)) :
    (optSplit (ι := Fin q) (α := RE)).symm p none = p.1 := rfl

theorem optSplit_symm_eq {q : ℕ} (a : RE) (r : Fin q → RE) :
    (optSplit (ι := Fin q) (α := RE)).symm (a, r) = fun o => Option.elim o a r := rfl

/-- **Bucket factorisation** with the degenerate cover (index `none` fixed at `zc`). -/
theorem bucket_factor {q : ℕ} (R : Finset (Fin 4)) (F : (Fin q → St) → ℚ)
    (cov : RE → ℚ) (zc : RE) (hcov : cov = fun z => if z = zc then 1 else 0) (H : Fin q → Ticket → Prop) :
    avg (fun b : Bucket q => Masks.ind (history H b) *
        Gfun R F (fun o => Option.elim o zc (fun i => outRE k x t0 (b i)))) =
      ∑ f : Option (Fin q) → RE, (∏ o, lawB k x t0 cov H o (f o)) * Gfun R F f := by
  subst hcov
  -- Right side: peel the cover index, which is a point mass at `zc`.
  have rhs : ∑ f : Option (Fin q) → RE,
        (∏ o, lawB k x t0 (fun z => if z = zc then 1 else 0) H o (f o)) * Gfun R F f =
      ∑ r : Fin q → RE, (∏ i, trueLawOf k x t0 (H i) (r i)) *
        Gfun R F (fun o => Option.elim o zc r) := by
    rw [← (optSplit (ι := Fin q) (α := RE)).symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single zc]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.prod_option, optSplit_symm_none, optSplit_symm_eq]
      simp only [Option.elim_some, lawB, if_true, one_mul]
    · intro a _ ha
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Fintype.prod_option, optSplit_symm_none]
      simp only [lawB, if_neg ha, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ zc) h
  rw [rhs]
  -- Left side: product indicator, then the pushforward of a product measure.
  have hp := pushforward (fun i y => Masks.ind (H i y)) (fun _ => outRE k x t0)
    (fun r => Gfun R F (fun o => Option.elim o zc r))
  beta_reduce at hp
  have hi : ∀ b : Bucket q, Masks.ind (history H b) = ∏ i, Masks.ind (H i (b i)) :=
    fun b => Masks.allProduct (fun i => H i (b i))
  unfold avg
  simp_rw [hi]
  rw [hp, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [trueLawOf_eq]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  ring

#print axioms parentsOf_card
#print axioms mem_parentsOf
#print axioms resolveSites
#print axioms noResolveAndArrive
#print axioms bucket_factor
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
