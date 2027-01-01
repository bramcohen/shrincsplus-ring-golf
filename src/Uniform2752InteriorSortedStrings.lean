import Uniform2752InteriorParamStrings
import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorted-date `StringLaw` and multiplicity conversion (`6.2.2.5.3.2`)

Implements `InteriorStringFibre2752.md §2`:
* `SortedDates D m`: monotone `m`-tuples of dates in a finite linear order `D`.
* `multProd ds`: product of dated factorials `∏ d : D, (card {i | ds i = d})!`.
* `orbit_card_mul_multProd`: `card {xs // sortDates xs = ds} * multProd ds = m!`.
* `sorted_sum_eq_unsorted`: converts a sorted-date sum with divisor `multProd ds`
  into the corresponding unsorted-date sum with divisor `m!`.
* `sortedMandatoryLaw`, `sortedOrdinaryLaw`, `sortedEmptyLaw`: `StringLaw (SortedDates D m)`
  constructors discharging `6.2.2.5.3.2.1–3` directly via `mandatoryRow`, `ordinaryRow`, `emptyRow`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
noncomputable section

section SortedDates
variable {D : Type} [Fintype D] [LinearOrder D] {m : ℕ}

/-- Monotone `m`-tuples of dates in `D`. -/
abbrev SortedDates (D : Type) [LinearOrder D] (m : ℕ) := {ds : Fin m → D // Monotone ds}

/-- Sort an arbitrary `m`-tuple `xs : Fin m → D` into `SortedDates D m` via `Tuple.sort`. -/
def sortDates (xs : Fin m → D) : SortedDates D m :=
  ⟨xs ∘ Tuple.sort xs, Tuple.monotone_sort xs⟩

/-- Product of dated multiplicity factorials `∏ d : D, (card {i | ds i = d})!`. -/
def multProd (ds : SortedDates D m) : ℕ :=
  ∏ d : D, ((univ.filter fun i : Fin m => ds.1 i = d).card).factorial

theorem multProd_pos (ds : SortedDates D m) : 0 < multProd ds :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- Two monotone `Fin m → D` functions with equal fiber cardinalities are equal. -/
private theorem monotone_eq_of_fiber_card {f g : Fin m → D} (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ d : D, (univ.filter fun i => f i = d).card = (univ.filter fun i => g i = d).card) :
    f = g := by
  by_contra hne
  have hex : ∃ n : ℕ, ∃ h : n < m, f ⟨n, h⟩ ≠ g ⟨n, h⟩ := by
    have : ∃ i : Fin m, f i ≠ g i := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := this
    exact ⟨i.val, i.isLt, hi⟩
  let n0 := Nat.find hex
  have hn0 : ∃ h : n0 < m, f ⟨n0, h⟩ ≠ g ⟨n0, h⟩ := Nat.find_spec hex
  obtain ⟨h0, hne0⟩ := hn0
  have hlt_eq : ∀ j : Fin m, j.val < n0 → f j = g j := by
    intro j hj
    by_contra hne'
    exact Nat.find_min hex hj ⟨j.isLt, hne'⟩
  have haux : ∀ (a b : Fin m → D), Monotone a → Monotone b →
      (∀ d : D, (univ.filter fun i => a i = d).card = (univ.filter fun i => b i = d).card) →
      (∀ j : Fin m, j.val < n0 → a j = b j) → a ⟨n0, h0⟩ < b ⟨n0, h0⟩ → False := by
    intro a b _ hb hc heq hlt
    let d := a ⟨n0, h0⟩
    have hss : univ.filter (fun j : Fin m => b j = d) ⊂ univ.filter (fun j : Fin m => a j = d) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨⟨n0, h0⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, ?_⟩
        simp only [mem_filter, mem_univ, true_and]
        exact ne_of_gt hlt
      · intro j hj
        have hbj : b j = d := (mem_filter.mp hj).2
        have hjlt : j.val < n0 := by
          by_contra hge
          have hle : (⟨n0, h0⟩ : Fin m) ≤ j := by
            change n0 ≤ j.val; omega
          have := hb hle
          exact not_lt_of_ge this (hbj.symm ▸ hlt)
        exact mem_filter.mpr ⟨mem_univ _, (heq j hjlt).trans hbj⟩
    have hclt := Finset.card_lt_card hss
    omega
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · exact haux f g hf hg hcard hlt_eq hlt
  · exact haux g f hg hf (fun d => (hcard d).symm) (fun j hj => (hlt_eq j hj).symm) hgt

theorem sortDates_comp_perm (xs : Fin m → D) (σ : Equiv.Perm (Fin m)) :
    sortDates (xs ∘ σ) = sortDates xs := by
  apply Subtype.ext
  apply monotone_eq_of_fiber_card (Tuple.monotone_sort _) (Tuple.monotone_sort _)
  intro d
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  let e := (Tuple.sort (xs ∘ σ)).trans (σ.trans (Tuple.sort xs).symm)
  refine Fintype.card_congr
    { toFun := fun i => ⟨e i.1, by
        have hi := (mem_filter.mp i.2).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [e, Function.comp] using hi⟩
      invFun := fun j => ⟨e.symm j.1, by
        have hj := (mem_filter.mp j.2).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [e, Function.comp] using hj⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.1)
      right_inv := fun j => Subtype.ext (e.apply_symm_apply j.1) }

theorem sortDates_of_monotone (ds : SortedDates D m) : sortDates ds.1 = ds := by
  apply Subtype.ext
  apply monotone_eq_of_fiber_card (Tuple.monotone_sort ds.1) ds.2
  intro d
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun i => ⟨Tuple.sort ds.1 i.1, by
        have hi := (mem_filter.mp i.2).2
        exact mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      invFun := fun j => ⟨(Tuple.sort ds.1).symm j.1, by
        have hj := (mem_filter.mp j.2).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [Function.comp] using hj⟩
      left_inv := fun i => Subtype.ext ((Tuple.sort ds.1).symm_apply_apply i.1)
      right_inv := fun j => Subtype.ext ((Tuple.sort ds.1).apply_symm_apply j.1) }

/-- Stabilizer of `ds` in `Equiv.Perm (Fin m)` bijects onto `∀ d : D, Equiv.Perm {i // ds.1 i = d}`. -/
private def stabEquiv (ds : SortedDates D m) :
    {τ : Equiv.Perm (Fin m) // ds.1 ∘ τ = ds.1} ≃ ∀ d : D, Equiv.Perm {i : Fin m // ds.1 i = d} where
  toFun τ d :=
    { toFun := fun i => ⟨τ.1 i.1, (congrFun τ.2 i.1).trans i.2⟩
      invFun := fun i => ⟨τ.1.symm i.1, by
        have h := congrFun τ.2 (τ.1.symm i.1)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
        exact h.symm.trans i.2⟩
      left_inv := fun i => Subtype.ext (τ.1.symm_apply_apply i.1)
      right_inv := fun i => Subtype.ext (τ.1.apply_symm_apply i.1) }
  invFun f :=
    ⟨{ toFun := fun i => (f (ds.1 i) ⟨i, rfl⟩).1
       invFun := fun i => ((f (ds.1 i)).symm ⟨i, rfl⟩).1
       left_inv := fun i => by
         have h1 : ds.1 (f (ds.1 i) ⟨i, rfl⟩).1 = ds.1 i := (f (ds.1 i) ⟨i, rfl⟩).2
         have hcast : ∀ (d : D) (hd : ds.1 (f (ds.1 i) ⟨i, rfl⟩).1 = d),
             ((f d).symm ⟨(f (ds.1 i) ⟨i, rfl⟩).1, hd⟩).1 = i := by
           intro d hd
           have hdeq : d = ds.1 i := hd.symm.trans h1
           subst hdeq
           exact congrArg Subtype.val ((f (ds.1 i)).symm_apply_apply ⟨i, rfl⟩)
         exact hcast _ rfl
       right_inv := fun i => by
         have h1 : ds.1 ((f (ds.1 i)).symm ⟨i, rfl⟩).1 = ds.1 i := ((f (ds.1 i)).symm ⟨i, rfl⟩).2
         have hcast : ∀ (d : D) (hd : ds.1 ((f (ds.1 i)).symm ⟨i, rfl⟩).1 = d),
             (f d ⟨((f (ds.1 i)).symm ⟨i, rfl⟩).1, hd⟩).1 = i := by
           intro d hd
           have hdeq : d = ds.1 i := hd.symm.trans h1
           subst hdeq
           exact congrArg Subtype.val ((f (ds.1 i)).apply_symm_apply ⟨i, rfl⟩)
         exact hcast _ rfl },
     by
       funext i
       exact (f (ds.1 i) ⟨i, rfl⟩).2⟩
  left_inv τ := by
    apply Subtype.ext; apply Equiv.ext; intro i; rfl
  right_inv f := by
    funext d; apply Equiv.ext; intro i
    apply Subtype.ext
    rcases i with ⟨i, hi⟩
    subst hi; rfl

theorem stab_card (ds : SortedDates D m) :
    Fintype.card {τ : Equiv.Perm (Fin m) // ds.1 ∘ τ = ds.1} = multProd ds := by
  rw [Fintype.card_congr (stabEquiv ds), Fintype.card_pi]
  unfold multProd
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype]

/-- **Orbit-stabilizer multiplicity identity (`6.2.2.5.3.2.3`):**
the number of unsorted `m`-tuples sorting to `ds` times `multProd ds` equals `m!`. -/
theorem orbit_card_mul_multProd (ds : SortedDates D m) :
    Fintype.card {xs : Fin m → D // sortDates xs = ds} * multProd ds = m.factorial := by
  rw [← stab_card ds, ← Fintype.card_prod]
  have hperm : Fintype.card (Equiv.Perm (Fin m)) = m.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hperm]
  symm
  refine Fintype.card_congr
    { toFun := fun σ =>
        let xs : Fin m → D := ds.1 ∘ σ.symm
        let hxs : sortDates xs = ds := by
          change sortDates (ds.1 ∘ σ.symm) = ds
          rw [sortDates_comp_perm, sortDates_of_monotone]
        let τ : Equiv.Perm (Fin m) := σ.symm.trans (Tuple.sort xs)
        ⟨⟨xs, hxs⟩, ⟨τ, by
          funext i
          have h := congrFun (congrArg Subtype.val hxs) i
          simpa [xs, τ, sortDates, Function.comp] using h⟩⟩
      invFun := fun p => (p.2.1.trans (Tuple.sort p.1.1).symm).symm
      left_inv := fun σ => by
        apply Equiv.ext; intro i
        simp [Equiv.trans_apply]
      right_inv := fun p => by
        rcases p with ⟨⟨xs, hxs⟩, ⟨τ, hτ⟩⟩
        have hxs_eq : ds.1 ∘ (τ.trans (Tuple.sort xs).symm) = xs := by
          funext i
          have h1 := congrFun hτ ((Tuple.sort xs).symm i)
          have h2 := congrFun (congrArg Subtype.val hxs) ((Tuple.sort xs).symm i)
          simp only [sortDates, Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
          exact h1.trans h2
        apply Prod.ext
        · apply Subtype.ext
          simpa [Equiv.symm_symm] using hxs_eq
        · apply Subtype.ext; apply Equiv.ext; intro i
          simp only [Equiv.symm_symm, Equiv.trans_apply]
          have hsort : Tuple.sort (ds.1 ∘ (τ.trans (Tuple.sort xs).symm)) = Tuple.sort xs := by
            rw [hxs_eq]
          rw [hsort, Equiv.symm_apply_apply] }

/-- **Sorted-to-unsorted sum identity (`6.2.2.5.3.2`):**
for any permutation-invariant `w` and monotone-order bill `F`, summing `w(ds) * F(ds) / multProd ds`
over sorted tuples equals `(1 / m!) * ∑ xs, w(xs) * F(sortDates xs)`. -/
theorem sorted_sum_eq_unsorted (w : (Fin m → D) → ℚ)
    (hinv : ∀ xs (σ : Equiv.Perm (Fin m)), w (xs ∘ σ) = w xs)
    (F : SortedDates D m → ℚ) :
    (∑ ds : SortedDates D m, w ds.1 * F ds / (multProd ds : ℚ)) =
      (∑ xs : Fin m → D, w xs * F (sortDates xs)) / (m.factorial : ℚ) := by
  have hm0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  rw [eq_div_iff hm0, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := sortDates) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun ds _ => ?_
  have hmp0 : (multProd ds : ℚ) ≠ 0 := by exact_mod_cast (multProd_pos ds).ne'
  have hconst : ∀ xs ∈ univ.filter (fun xs : Fin m → D => sortDates xs = ds),
      w xs * F (sortDates xs) = w ds.1 * F ds := by
    intro xs hxs
    have heq : sortDates xs = ds := (mem_filter.mp hxs).2
    rw [heq]
    have hxs_eq : xs ∘ Tuple.sort xs = ds.1 := congrArg Subtype.val heq
    rw [← hxs_eq, hinv xs (Tuple.sort xs)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((univ.filter fun xs : Fin m → D => sortDates xs = ds).card : ℚ) *
      (multProd ds : ℚ) = (m.factorial : ℚ) := by
    have h := orbit_card_mul_multProd ds
    rw [Fintype.card_subtype] at h
    exact_mod_cast h
  field_simp [hmp0]
  linarith [congrArg (fun t => w ds.1 * F ds * t) hcard]

/-- Sorted-date `StringLaw` for the compulsory-arrival branch (`mandatoryRow`). -/
def sortedMandatoryLaw (p : D → ℚ) (P c factor : ℚ)
    (cap : ∀ d, p d ≤ P) (pos : 0 ≤ factor)
    (w : (Fin m → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs)
    (hinv : ∀ xs (σ : Equiv.Perm (Fin m)), w (xs ∘ σ) = w xs) :
    StringLaw (SortedDates D m) where
  weight ds :=
    (factor * w ds.1 * ∏ i : Fin m, net (p (ds.1 i)) c i.val) /
      ((2 * 2048 : ℚ) ^ m * (multProd ds : ℚ))
  price := factor * (((∑ xs : Fin m → D, w xs) / divisor 2048 m) * ∏ i : Fin m, net P c i.val)
  pos ds := div_nonneg
    (mul_nonneg (mul_nonneg pos (nn ds.1)) (prod_nonneg fun _ _ => le_max_right _ _))
    (mul_nonneg (by positivity) (by exact_mod_cast (multProd_pos ds).le))
  bound := by
    have hdiv : ∀ ds : SortedDates D m,
        (factor * w ds.1 * ∏ i : Fin m, net (p (ds.1 i)) c i.val) /
          ((2 * 2048 : ℚ) ^ m * (multProd ds : ℚ)) =
        (w ds.1 * (factor * ∏ i : Fin m, net (p (ds.1 i)) c i.val) / (multProd ds : ℚ)) /
          (2 * 2048 : ℚ) ^ m := by
      intro ds; ring
    simp_rw [hdiv, ← Finset.sum_div]
    rw [sorted_sum_eq_unsorted w hinv (fun ds => factor * ∏ i : Fin m, net (p (ds.1 i)) c i.val)]
    have hrew :
        ((∑ xs : Fin m → D, w xs * (factor * ∏ i : Fin m, net (p ((sortDates xs).1 i)) c i.val)) /
          (m.factorial : ℚ)) / (2 * 2048 : ℚ) ^ m =
        (∑ xs : Fin m → D, factor * w xs * ∏ i : Fin m, net (p (xs (Tuple.sort xs i))) c i.val) /
          divisor 2048 m := by
      unfold divisor sortDates
      rw [div_div, mul_comm (m.factorial : ℚ)]
      congr 1
      refine Finset.sum_congr rfl fun xs _ => by simp only [Function.comp_apply]; ring
    rw [hrew]
    exact mandatoryRow p P c factor cap pos Tuple.sort w nn

/-- Sorted-date `StringLaw` for the ordinary nonempty-extra branch (`ordinaryRow`). -/
def sortedOrdinaryLaw (p : D → ℚ) (P c : ℚ) (cap : ∀ d, p d ≤ P)
    (w : (Fin (m + 1) → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs)
    (hinv : ∀ xs (σ : Equiv.Perm (Fin (m + 1))), w (xs ∘ σ) = w xs) :
    StringLaw (SortedDates D (m + 1)) where
  weight ds :=
    w ds.1 * bill p c ds.1 (Equiv.refl _) / ((2 * 2048 : ℚ) ^ (m + 1) * (multProd ds : ℚ))
  price := ∑ d : D, forced 2048 w d * net (p d) c 0 / (2 * 2048 * (m + 1)) * tail (n := m) P c
  pos ds := div_nonneg
    (mul_nonneg (nn ds.1) (prod_nonneg fun _ _ => le_max_right _ _))
    (mul_nonneg (by positivity) (by exact_mod_cast (multProd_pos ds).le))
  bound := by
    have hdiv : ∀ ds : SortedDates D (m + 1),
        w ds.1 * bill p c ds.1 (Equiv.refl _) / ((2 * 2048 : ℚ) ^ (m + 1) * (multProd ds : ℚ)) =
        (w ds.1 * bill p c ds.1 (Equiv.refl _) / (multProd ds : ℚ)) / (2 * 2048 : ℚ) ^ (m + 1) := by
      intro ds; ring
    simp_rw [hdiv, ← Finset.sum_div]
    rw [sorted_sum_eq_unsorted w hinv (fun ds => bill p c ds.1 (Equiv.refl _))]
    have hrew :
        ((∑ xs : Fin (m + 1) → D, w xs * bill p c (sortDates xs).1 (Equiv.refl _)) /
          ((m + 1).factorial : ℚ)) / (2 * 2048 : ℚ) ^ (m + 1) =
        (∑ xs : Fin (m + 1) → D, w xs * bill p c xs (Tuple.sort xs)) / divisor 2048 (m + 1) := by
      unfold divisor sortDates bill
      rw [div_div, mul_comm ((m + 1).factorial : ℚ)]
      congr 1
    rw [hrew]
    exact ordinaryRow p P c cap Tuple.sort w nn

/-- Sorted-date `StringLaw` for the empty-extra branch (`emptyRow`). -/
def sortedEmptyLaw (w : (Fin 0 → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) :
    StringLaw (SortedDates D 0) where
  weight ds := w ds.1
  price := w Fin.elim0
  pos ds := nn ds.1
  bound := by
    let d0 : SortedDates D 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    rw [Finset.sum_eq_single_of_mem d0 (mem_univ _)
      (fun x _ ne => (ne (Subtype.ext (funext fun i => Fin.elim0 i))).elim)]

end SortedDates

#print axioms orbit_card_mul_multProd
#print axioms sorted_sum_eq_unsorted
#print axioms sortedMandatoryLaw
#print axioms sortedOrdinaryLaw
#print axioms sortedEmptyLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
