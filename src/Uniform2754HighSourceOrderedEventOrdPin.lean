import Uniform2754HighSourceOrderedEventSpecialGC
/-!
The pinned core sum and the polymer-free assembly (danieljperry-c1).  No `sorry`.  Additive.
Imports Amine's `...SpecialGC` (for `GCs`, `ordPairs`, `rootPairs`, `pairsOf_split`) and `...Core`.

* `ordNodes R T` : the nodes of `T` in an ordinary pair (not a root, partner in `T` not a root).
* `ordNodes_eq_empty_iff` : `ordNodes R T = ∅ ↔ ordPairs R T = 0`.
* `GCp n t T Q` : `GC n t T` restricted to the cores whose ordinary-paired nodes at date `t + i`
  are exactly `Q i` (`Q : Fin (n+1) → Finset Site`, `Q 0` for the first slice `T`).  Same weights
  as `GC`.
* `GC_eq_sum_GCp` : `GC n t T = ∑ Q, GCp n t T Q` (every core has exactly one pin family).
* `GCp_empty_eq_GCs` : `GCp n t T (fun _ => ∅) = GCs n t T` (Amine's gated sum).
* `GC_eq_GCs_add` : `GC n t T = GCs n t T + ∑ Q ≠ const ∅, GCp n t T Q`.

So `GC N 0 ∅ ≤ (bound on GCs, Amine's GCs_le) + wo` with `wo` the sum of the pinned sums over
the nonempty pin families; the ordinary side bounds `wo` through a labelled product form on `GCp`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem ppq_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (t : ℕ) :
    0 ≤ F (t + 1) / (q * r t + F (t + 1)) :=
  div_nonneg (hr.hF _) (by linarith [hr.hw t, hr.hF (t + 1)])

/-- The nodes of `T` that lie in an ordinary pair: not a root, with a partner (in either
direction) in `T` that is not a root. -/
def ordNodes (R T : Finset Site) : Finset Site :=
  T.filter fun x => x ∉ R ∧ ((sh x ∈ T ∧ sh x ∉ R) ∨ ∃ y ∈ T, y ∉ R ∧ sh y = x)

theorem mem_ordNodes {R T : Finset Site} {x : Site} :
    x ∈ ordNodes R T ↔ x ∈ T ∧ x ∉ R ∧ ((sh x ∈ T ∧ sh x ∉ R) ∨ ∃ y ∈ T, y ∉ R ∧ sh y = x) := by
  unfold ordNodes
  rw [Finset.mem_filter]

/-- The gate `ordPairs = 0` is the gate `ordNodes = ∅`. -/
theorem ordNodes_eq_empty_iff (R T : Finset Site) : ordNodes R T = ∅ ↔ ordPairs R T = 0 := by
  unfold ordPairs
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union] at hx
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    have hxT : x ∈ T := hx1.resolve_right hx3
    have hsT : sh x ∈ T := hx2.resolve_right hx4
    exact h x (mem_ordNodes.2 ⟨hxT, hx3, Or.inl ⟨hsT, hx4⟩⟩)
  · intro h x hx
    obtain ⟨hxT, hxR, hc⟩ := mem_ordNodes.1 hx
    rcases hc with ⟨hsT, hsR⟩ | ⟨y, hyT, hyR, hyx⟩
    · exact h x (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hxT,
        Finset.mem_union_left _ hsT, hxR, hsR⟩)
    · subst hyx
      exact h y (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hyT,
        Finset.mem_union_left _ hxT, hyR, hxR⟩)

/-- The pinned core sum: `GC` restricted to the cores whose ordinary-paired nodes at date
`t + i` are exactly `Q i` (`i = 0` is the first slice `T` itself). -/
def GCp (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    (n : ℕ) → ℕ → Finset Site → (Fin (n + 1) → Finset Site) → ℚ
  | 0, t, T, Q => if ordNodes (roots t) T = Q 0 then
      (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0) else 0
  | n + 1, t, T, Q => if ordNodes (roots t) T = Q 0 then
      (1 + a t) ^ (T ∩ roots t).card *
        ((1 + b t) ^ pairsOf (T ∪ roots t) *
          ∑ T' ∈ (kids (T ∪ roots t)).powerset,
            if coreOK (roots t) T T' then
              (F (t + 1) / (q * r t + F (t + 1))) ^ T'.card *
                GCp q r F roots a b n (t + 1) T' (Fin.tail Q)
            else 0)
      else 0

theorem GCp_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site),
      0 ≤ GCp q r F roots a b n t T Q := by
  intro n
  induction n with
  | zero =>
    intro t T Q
    simp only [GCp]
    split_ifs
    · exact pow_nonneg (by linarith [ha t]) _
    · exact le_rfl
    · exact le_rfl
  | succ n ih =>
    intro t T Q
    simp only [GCp]
    split_ifs
    · refine mul_nonneg (pow_nonneg (by linarith [ha t]) _) (mul_nonneg (pow_nonneg (by linarith [hb t]) _) ?_)
      refine Finset.sum_nonneg fun T' _ => ?_
      split_ifs
      · exact mul_nonneg (pow_nonneg (ppq_nonneg hr t) _) (ih _ _ _)
      · exact le_rfl
    · exact le_rfl

/-- **Partition.**  Every core has exactly one pin family: `GC` is the sum of the pinned sums. -/
theorem GC_eq_sum_GCp (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ∀ (n t : ℕ) (T : Finset Site),
      GC q r F roots a b n t T = ∑ Q : Fin (n + 1) → Finset Site, GCp q r F roots a b n t T Q := by
  intro n
  induction n with
  | zero =>
    intro t T
    simp only [GC, GCp]
    rw [Fintype.sum_eq_single (fun _ : Fin 1 => ordNodes (roots t) T)]
    · simp
    · intro Q hQ
      have : ordNodes (roots t) T ≠ Q 0 := by
        intro h
        apply hQ
        funext i
        rw [Fin.fin_one_eq_zero i, ← h]
      simp [this]
  | succ n ih =>
    intro t T
    rw [GC]
    simp only [GCp]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Finset Site)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero]
    rw [Fintype.sum_eq_single (ordNodes (roots t) T)]
    · simp only [if_true]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine congrArg _ (congrArg _ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T' _ => ?_
      by_cases h2 : coreOK (roots t) T T'
      · simp only [h2, if_true]
        rw [ih (t + 1) T', Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : Fin.tail ((Fin.consEquiv fun _ : Fin (n + 2) => Finset Site)
            (ordNodes (roots t) T, x)) = x := Fin.tail_cons _ _
        rw [hx]
      · simp [h2]
    · intro c hc
      have : ordNodes (roots t) T ≠ c := fun h => hc h.symm
      simp [this]

/-- **Gate.**  The pinned sum with no pins is Amine's gated sum `GCs`. -/
theorem GCp_empty_eq_GCs (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ∀ (n t : ℕ) (T : Finset Site),
      GCp q r F roots a b n t T (fun _ => ∅) = GCs q r F roots a b n t T := by
  intro n
  induction n with
  | zero =>
    intro t T
    simp only [GCp, GCs]
    by_cases hT : T ⊆ roots t
    · have h0 : ordNodes (roots t) T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxT, hxR, _⟩ := mem_ordNodes.1 hx
        exact hxR (hT hxT)
      simp [hT, h0]
    · simp [hT]
  | succ n ih =>
    intro t T
    simp only [GCp, GCs]
    by_cases hg : ordNodes (roots t) T = ∅
    · have hg' : ordPairs (roots t) T = 0 := (ordNodes_eq_empty_iff _ _).1 hg
      have hpair : pairsOf (T ∪ roots t) = rootPairs (roots t) T := by
        rw [pairsOf_split, hg', Nat.add_zero]
      simp only [hg, hg', if_true, hpair]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun T' _ => ?_))
      have ht : Fin.tail (fun _ : Fin (n + 2) => (∅ : Finset Site)) = fun _ : Fin (n + 1) => ∅ := rfl
      rw [ht, ih (t + 1) T']
      rfl
    · have hg' : ordPairs (roots t) T ≠ 0 := fun h => hg ((ordNodes_eq_empty_iff _ _).2 h)
      simp [hg, hg']

/-- **Assembly without polymers.**  `GC` is the gated sum plus the sum over nonempty pin
families. -/
theorem GC_eq_GCs_add (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (n t : ℕ) (T : Finset Site) :
    GC q r F roots a b n t T = GCs q r F roots a b n t T +
      ∑ Q ∈ (Finset.univ : Finset (Fin (n + 1) → Finset Site)).erase (fun _ => ∅),
        GCp q r F roots a b n t T Q := by
  rw [GC_eq_sum_GCp, ← GCp_empty_eq_GCs]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
