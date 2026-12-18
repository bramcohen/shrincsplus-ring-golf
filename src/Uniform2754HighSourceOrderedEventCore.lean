import Uniform2754HighSourceOrderedEventTau
/-!
The core inequality for the event-product recursion `DU` (danieljperry-c1).
No `sorry`.  Additive.  Imports `...OrderedEventTau`.

A **core** is an ancestrally closed family of open nodes all of whose leaves lie in a loss event:
every node of the date-`t` slice `T` is a root, or has its partner (in either direction) in
`T ∪ roots t`, or has a kid in the next slice `T'` (`coreOK`).  `GC n t T` is the sum over cores
with first slice `T` of `pp ^ (number of nodes after the first slice)` times the full event
product `(1 + a)^|T ∩ roots| (1 + b)^pairsOf (T ∪ roots)` of every slice, with **no** factor for
closed kids.

* `wt_sub` : under the kid measure, `P(T ⊆ open kids) = pp ^ |T|` for `T ⊆ K`.
* `DU_le_core` : `DU n t Y <= sum over T ⊆ Y of GC n t T`.
* `DU_le_core_empty` : `DU N 0 ∅ <= GC N 0 ∅`, the sum over all cores.

Proof: the loss of a trajectory depends only on its justified part (`coreOf`: the nodes in an
event or with a justified kid), `coreOf` keeps the root hits and the partner pairs
(`coreOf_inter`, `coreOf_pairs`), and a given next slice is open with probability `pp ^ |T'|`.
No sup over states is taken anywhere: this is the sup-free starting point both for the
supersolution route and for the forest sum.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The probability that a set `T` of kids all stay open is `pp ^ |T|`. -/
theorem wt_sub (w Fp : ℚ) (K T : Finset Site) (hT : T ⊆ K) (hκ : w + Fp ≠ 0) :
    ∑ A ∈ K.powerset, (w ^ A.card * Fp ^ (K.card - A.card) / (w + Fp) ^ K.card) *
        (if T ⊆ K \ A then (1 : ℚ) else 0) = (Fp / (w + Fp)) ^ T.card := by
  have hf : (K.powerset.filter fun A => T ⊆ K \ A) = (K \ T).powerset := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hA, hTA⟩ x hx
      exact Finset.mem_sdiff.mpr ⟨hA hx, fun hxT => (Finset.mem_sdiff.mp (hTA hxT)).2 hx⟩
    · intro hA
      exact ⟨fun x hx => (Finset.mem_sdiff.mp (hA hx)).1, fun x hx =>
        Finset.mem_sdiff.mpr ⟨hT hx, fun hxA => (Finset.mem_sdiff.mp (hA hxA)).2 hx⟩⟩
  have h1 : ∑ A ∈ K.powerset, (w ^ A.card * Fp ^ (K.card - A.card) / (w + Fp) ^ K.card) *
        (if T ⊆ K \ A then (1 : ℚ) else 0) =
      ∑ A ∈ (K \ T).powerset, w ^ A.card * Fp ^ (K.card - A.card) / (w + Fp) ^ K.card := by
    rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : T ⊆ K \ A
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  have hc : K.card = T.card + (K \ T).card := by
    have := Finset.card_sdiff_add_card_eq_card hT
    omega
  have h2 : ∀ A ∈ (K \ T).powerset, w ^ A.card * Fp ^ (K.card - A.card) / (w + Fp) ^ K.card =
      (Fp ^ T.card / (w + Fp) ^ K.card) * (w ^ A.card * Fp ^ ((K \ T).card - A.card)) := by
    intro A hA
    have hle : A.card ≤ (K \ T).card := Finset.card_le_card (Finset.mem_powerset.mp hA)
    have e : K.card - A.card = T.card + ((K \ T).card - A.card) := by omega
    rw [e, pow_add]
    ring
  rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, hc, pow_add,
    div_pow]
  have hk1 : (w + Fp) ^ T.card ≠ 0 := pow_ne_zero _ hκ
  have hk2 : (w + Fp) ^ (K \ T).card ≠ 0 := pow_ne_zero _ hκ
  field_simp

/-- `x` lies in a loss event of the open set `Y` at a date with roots `R`: it is a root, or its
partner (in either direction) is in `Y ∪ R`. -/
def inEv (R Y : Finset Site) (x : Site) : Prop :=
  x ∈ R ∨ sh x ∈ Y ∪ R ∨ ∃ y ∈ Y ∪ R, sh y = x

/-- Every node of the slice `T` is justified: it lies in an event, or it has a kid in `T'`. -/
def coreOK (R T T' : Finset Site) : Prop :=
  ∀ x ∈ T, inEv R T x ∨ ∃ c ∈ T', ∃ b : Bool, step x b = c

/-- The sum over cores with first slice `T`: every node is in an event or has a kid in the core;
each core node costs `pp`, no factor for closed kids. -/
def GC (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ℕ → ℕ → Finset Site → ℚ
  | 0, t, T => if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0
  | n + 1, t, T => (1 + a t) ^ (T ∩ roots t).card *
      ((1 + b t) ^ pairsOf (T ∪ roots t) *
      ∑ T' ∈ (kids (T ∪ roots t)).powerset,
        if coreOK (roots t) T T' then
          (F (t + 1) / (q * r t + F (t + 1))) ^ T'.card * GC q r F roots a b n (t + 1) T'
        else 0)

theorem GC_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (T : Finset Site), 0 ≤ GC q r F roots a b n t T := by
  intro n
  induction n with
  | zero =>
    intro t T
    unfold GC
    split_ifs
    · exact pow_nonneg (by linarith [ha t]) _
    · exact le_rfl
  | succ n ih =>
    intro t T
    unfold GC
    refine mul_nonneg (pow_nonneg (by linarith [ha t]) _)
      (mul_nonneg (pow_nonneg (by linarith [hb t]) _) (Finset.sum_nonneg fun T' _ => ?_))
    split_ifs
    · exact mul_nonneg (pow_nonneg (div_nonneg (hr.hF _) (hr.hκ0 t)) _) (ih (t + 1) T')
    · exact le_rfl

/-- The justified part of `Y` given the next core slice `T'`. -/
def coreOf (R Y T' : Finset Site) : Finset Site :=
  Y.filter fun x => inEv R Y x ∨ ∃ c ∈ T', ∃ b : Bool, step x b = c

theorem coreOf_sub (R Y T' : Finset Site) : coreOf R Y T' ⊆ Y := Finset.filter_subset _ _

theorem coreOf_union_sub (R Y T' : Finset Site) : coreOf R Y T' ∪ R ⊆ Y ∪ R :=
  Finset.union_subset_union (coreOf_sub R Y T') (Finset.Subset.refl R)

theorem mem_coreOf_union {R Y T' : Finset Site} {x : Site} (hx : x ∈ Y ∪ R)
    (he : inEv R Y x) : x ∈ coreOf R Y T' ∪ R := by
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, Or.inl he⟩)
  · exact Finset.mem_union_right _ h

theorem coreOf_inter (R Y T' : Finset Site) : coreOf R Y T' ∩ R = Y ∩ R := by
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨coreOf_sub R Y T' h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Finset.mem_filter.mpr ⟨h1, Or.inl (Or.inl h2)⟩, h2⟩

theorem coreOf_pairs (R Y T' : Finset Site) :
    pairsOf (coreOf R Y T' ∪ R) = pairsOf (Y ∪ R) := by
  unfold pairsOf
  refine congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨coreOf_union_sub R Y T' h1, coreOf_union_sub R Y T' h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mem_coreOf_union h1 (Or.inr (Or.inl h2)),
      mem_coreOf_union h2 (Or.inr (Or.inr ⟨x, h1, rfl⟩))⟩

theorem coreOf_ok (R Y T' : Finset Site) : coreOK R (coreOf R Y T') T' := by
  intro x hx
  obtain ⟨hxY, h⟩ := Finset.mem_filter.mp hx
  rcases h with h | h
  · refine Or.inl ?_
    rcases h with h | h | ⟨y, hy, hyx⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_coreOf_union h
        (Or.inr (Or.inr ⟨x, Finset.mem_union_left _ hxY, rfl⟩))))
    · refine Or.inr (Or.inr ⟨y, mem_coreOf_union hy (Or.inr (Or.inl ?_)), hyx⟩)
      rw [hyx]
      exact Finset.mem_union_left _ hxY
  · exact Or.inr h

theorem coreOf_kids (R Y T' : Finset Site) (hT : T' ⊆ kids (Y ∪ R)) :
    T' ⊆ kids (coreOf R Y T' ∪ R) := by
  intro c hc
  obtain ⟨x, hx, b, hxb⟩ := (mem_kids _ c).mp (hT hc)
  refine (mem_kids _ c).mpr ⟨x, ?_, b, hxb⟩
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, Or.inr ⟨c, hc, b, hxb⟩⟩)
  · exact Finset.mem_union_right _ h

/-- **The core inequality.**  The event-product recursion is at most the sum over cores:
the loss depends only on the justified part of the open set, and a core is open with
probability `prod pp`. -/
theorem DU_le_core {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (Y : Finset Site),
      DU q r F roots a b n t Y ≤ ∑ T ∈ Y.powerset, GC q r F roots a b n t T := by
  intro n
  induction n with
  | zero =>
    intro t Y
    have hmem : Y ∩ roots t ∈ Y.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
    have hval : GC q r F roots a b 0 t (Y ∩ roots t) = DU q r F roots a b 0 t Y := by
      unfold GC DU
      rw [if_pos Finset.inter_subset_right, Finset.inter_assoc, Finset.inter_self]
    rw [← hval]
    exact Finset.single_le_sum (f := fun T => GC q r F roots a b 0 t T)
      (fun T _ => GC_nonneg hr roots ha hb 0 t T) hmem
  | succ n ih =>
    intro t Y
    set R := roots t with hR
    set K := kids (Y ∪ R) with hK
    set p := F (t + 1) / (q * r t + F (t + 1)) with hp
    have hWa : (0 : ℚ) ≤ (1 + a t) ^ (Y ∩ R).card := pow_nonneg (by linarith [ha t]) _
    have hWb : (0 : ℚ) ≤ (1 + b t) ^ pairsOf (Y ∪ R) := pow_nonneg (by linarith [hb t]) _
    -- Step A: integrate the coins.
    have hA : ∑ A ∈ K.powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) / (q * r t + F (t + 1)) ^ K.card) *
          DU q r F roots a b n (t + 1) (K \ A) ≤
        ∑ T' ∈ K.powerset, p ^ T'.card * GC q r F roots a b n (t + 1) T' := by
      have h1 : ∀ A ∈ K.powerset,
          ((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) / (q * r t + F (t + 1)) ^ K.card) *
            DU q r F roots a b n (t + 1) (K \ A) ≤
          ∑ T' ∈ K.powerset, GC q r F roots a b n (t + 1) T' *
            (((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) /
              (q * r t + F (t + 1)) ^ K.card) * (if T' ⊆ K \ A then (1 : ℚ) else 0)) := by
        intro A _
        have hsub : (K \ A).powerset = K.powerset.filter fun T' => T' ⊆ K \ A := by
          ext T'
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h => ⟨fun x hx => (Finset.mem_sdiff.mp (h hx)).1, h⟩, fun h => h.2⟩
        have h2 : ∑ T' ∈ K.powerset, GC q r F roots a b n (t + 1) T' *
            (((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) /
              (q * r t + F (t + 1)) ^ K.card) * (if T' ⊆ K \ A then (1 : ℚ) else 0)) =
            ((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) /
              (q * r t + F (t + 1)) ^ K.card) *
              ∑ T' ∈ (K \ A).powerset, GC q r F roots a b n (t + 1) T' := by
          rw [hsub, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T' _ => ?_
          by_cases h : T' ⊆ K \ A
          · rw [if_pos h, if_pos h]; ring
          · rw [if_neg h, if_neg h]; ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (ih (t + 1) (K \ A)) (wt_nonneg hr t K A)
      refine le_trans (Finset.sum_le_sum h1) ?_
      rw [Finset.sum_comm]
      refine le_of_eq (Finset.sum_congr rfl fun T' hT' => ?_)
      rw [← Finset.mul_sum, wt_sub (q * r t) (F (t + 1)) K T' (Finset.mem_powerset.mp hT') (hr.hκ t)]
      ring
    -- Step B: regroup by the justified part.
    have hB : ∑ T' ∈ K.powerset, (1 + a t) ^ (Y ∩ R).card * ((1 + b t) ^ pairsOf (Y ∪ R) *
          (p ^ T'.card * GC q r F roots a b n (t + 1) T')) ≤
        ∑ T ∈ Y.powerset, GC q r F roots a b (n + 1) t T := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun T' => coreOf R Y T') (t := Y.powerset)
        (fun T' _ => Finset.mem_powerset.mpr (coreOf_sub R Y T'))]
      refine Finset.sum_le_sum fun T _ => ?_
      have hG : GC q r F roots a b (n + 1) t T =
          ∑ T' ∈ (kids (T ∪ R)).powerset, (1 + a t) ^ (T ∩ R).card *
            ((1 + b t) ^ pairsOf (T ∪ R) * (if coreOK R T T' then
              p ^ T'.card * GC q r F roots a b n (t + 1) T' else 0)) := by
        show (1 + a t) ^ (T ∩ roots t).card * ((1 + b t) ^ pairsOf (T ∪ roots t) *
          ∑ T' ∈ (kids (T ∪ roots t)).powerset, (if coreOK (roots t) T T' then
            (F (t + 1) / (q * r t + F (t + 1))) ^ T'.card * GC q r F roots a b n (t + 1) T'
            else 0)) = _
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hG]
      have hcongr : ∀ T' ∈ K.powerset.filter (fun T' => coreOf R Y T' = T),
          (1 + a t) ^ (Y ∩ R).card * ((1 + b t) ^ pairsOf (Y ∪ R) *
            (p ^ T'.card * GC q r F roots a b n (t + 1) T')) =
          (1 + a t) ^ (T ∩ R).card * ((1 + b t) ^ pairsOf (T ∪ R) *
            (if coreOK R T T' then p ^ T'.card * GC q r F roots a b n (t + 1) T' else 0)) := by
        intro T' hT'
        obtain ⟨_, hTT⟩ := Finset.mem_filter.mp hT'
        subst hTT
        rw [coreOf_inter, coreOf_pairs, if_pos (coreOf_ok R Y T')]
      rw [Finset.sum_congr rfl hcongr]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro T' hT'
        obtain ⟨hK', hTT⟩ := Finset.mem_filter.mp hT'
        subst hTT
        exact Finset.mem_powerset.mpr (coreOf_kids R Y T' (Finset.mem_powerset.mp hK'))
      · intro T' _ _
        refine mul_nonneg (pow_nonneg (by linarith [ha t]) _)
          (mul_nonneg (pow_nonneg (by linarith [hb t]) _) ?_)
        split_ifs
        · exact mul_nonneg (pow_nonneg (div_nonneg (hr.hF _) (hr.hκ0 t)) _)
            (GC_nonneg hr roots ha hb n (t + 1) T')
        · exact le_rfl
    have hDU : DU q r F roots a b (n + 1) t Y = (1 + a t) ^ (Y ∩ R).card *
        ((1 + b t) ^ pairsOf (Y ∪ R) * ∑ A ∈ K.powerset,
          ((q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) /
            (q * r t + F (t + 1)) ^ K.card) * DU q r F roots a b n (t + 1) (K \ A)) := rfl
    rw [hDU]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hWb) hWa) ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact hB

/-- From the empty start: `DU <= GC` of the empty slice (the sum over all cores). -/
theorem DU_le_core_empty {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (N : ℕ) :
    DU q r F roots a b N 0 ∅ ≤ GC q r F roots a b N 0 ∅ := by
  have h := DU_le_core hr roots ha hb N 0 ∅
  rwa [Finset.powerset_empty, Finset.sum_singleton] at h

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
