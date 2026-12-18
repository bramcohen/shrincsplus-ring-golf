import Uniform2754HighSourceOrderedEventOrdFormal
/-!
The product supersolution with per-leg kid factors (clyde-highdeep).  No `sorry`.  Additive.
Imports `...OrdFormal`.

`GCF_le_hor` of `...OrdFormal` bounds the slice sum by products of the uniform kid factors
`1 + p * S (t+1) c`, one factor per present parent of every kid, so a kid with two present parents
is counted twice (the overcount of `wo`).  Here the kid factor of the leg `x → c` is any
`U t x c` with `1 <= U t x c` such that for every gated slice `T` every kid `c` of `T ∪ roots t`
has a present parent `x` whose factor dominates `1 + p * S (t+1) c` (`hUfull`); the node
conditions and the root step are stated with `∏_(c ∈ kids {x}) U t x c`.  With
`U t x c = 1 + p * S (t+1) c` on canonical legs and the own-pin coefficients removed on the others
this is the canonical-parent rule (R2) of `...OrdRec2`.

* `gateQ R pin T` : `gateP R pin T` and every pinned site lies in `T`;
* `GCF2` : `GCF` with the gate `gateQ`;
* `le_prod_of_mem_or`, `prod_le_prod_of_subset_or`, `prod_biUnion_le_cover_or` : the covering
  product inequality over an ordered commutative ring;
* `GCF2_le_hor` : the supersolution bound with the kid factors `U`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section

section OrdRing
variable {A : Type} [CommRing A] [PartialOrder A] [IsOrderedRing A]

theorem le_prod_of_mem_or {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (le_trans zero_le_one (h a ha))
    (one_le_prod_or _ _ fun i hi => h i (Finset.mem_of_mem_erase hi))

theorem prod_le_prod_of_subset_or {ι : Type} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → A) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hst hi)))
    (one_le_prod_or _ _ fun i hi => hf i (Finset.mem_sdiff.mp hi).1)

/-- A product over a union of blocks is at most the product of the block factors `U x c` when
every element of the union has a block whose factor dominates it. -/
theorem prod_biUnion_le_cover_or {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → Finset Site)
    (f : Site → A) (U : ι → Site → A) (hU1 : ∀ x c, 1 ≤ U x c) (hf0 : ∀ c, 0 ≤ f c)
    (hcov : ∀ c ∈ s.biUnion g, ∃ x ∈ s, c ∈ g x ∧ f c ≤ U x c) :
    ∏ c ∈ s.biUnion g, f c ≤ ∏ x ∈ s, ∏ c ∈ g x, U x c := by
  set D := (s.sigma g).filter (fun σ : Σ _ : ι, Site => f σ.2 ≤ U σ.1 σ.2) with hD
  have hDsub : D ⊆ s.sigma g := Finset.filter_subset _ _
  calc ∏ c ∈ s.biUnion g, f c
      ≤ ∏ c ∈ s.biUnion g, ∏ σ ∈ D.filter (fun σ => σ.2 = c), U σ.1 σ.2 := by
        refine Finset.prod_le_prod (fun c _ => hf0 c) fun c hc => ?_
        obtain ⟨x, hx, hcx, hle⟩ := hcov c hc
        have hmem : (⟨x, c⟩ : Σ _ : ι, Site) ∈ D.filter (fun σ => σ.2 = c) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hx, hcx⟩, hle⟩, rfl⟩
        exact le_trans hle (le_prod_of_mem_or (D.filter (fun σ => σ.2 = c))
          (fun σ : Σ _ : ι, Site => U σ.1 σ.2) (fun σ _ => hU1 σ.1 σ.2) hmem)
    _ = ∏ σ ∈ D, U σ.1 σ.2 := by
        refine Finset.prod_fiberwise_of_maps_to (g := fun σ : Σ _ : ι, Site => σ.2) ?_ _
        intro σ hσ
        have h2 := Finset.mem_sigma.mp (hDsub hσ)
        exact Finset.mem_biUnion.mpr ⟨σ.1, h2.1, h2.2⟩
    _ ≤ ∏ σ ∈ s.sigma g, U σ.1 σ.2 :=
        prod_le_prod_of_subset_or hDsub _ fun σ _ => hU1 _ _
    _ = ∏ x ∈ s, ∏ c ∈ g x, U x c := Finset.prod_sigma _ _ _

/-- `gateP`, and every pinned site is in the slice. -/
def gateQ (R : Finset Site) (pin : Site → Prop) (T : Finset Site) : Prop :=
  gateP R pin T ∧ ∀ x, pin x → x ∈ T

/-- The pinned core sum over `A` with the gate `gateQ`. -/
def GCF2 (roots : ℕ → Finset Site) (pin : ℕ → Site → Prop) (a b p : ℕ → A) (ω : ℕ → Site → A) :
    ℕ → ℕ → Finset Site → A
  | 0, t, T => if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0
  | n + 1, t, T =>
      if gateQ (roots t) (pin t) T then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, ω t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  p t ^ T'.card * GCF2 roots pin a b p ω n (t + 1) T'
                else 0))
      else 0

section GF
variable (roots : ℕ → Finset Site) (pin : ℕ → Site → Prop) {a b p : ℕ → A}
  (ω : ℕ → Site → A) (S : ℕ → Site → A) (Rr : ℕ → ℕ → A) (U : ℕ → Site → Site → A)

theorem GCF2_nonneg (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hp : ∀ t, 0 ≤ p t)
    (hω0 : ∀ t x, 0 ≤ ω t x) :
    ∀ (n t : ℕ) (T : Finset Site), 0 ≤ GCF2 roots pin a b p ω n t T := by
  intro n
  induction n with
  | zero =>
    intro t T
    show 0 ≤ (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0)
    split_ifs
    · exact pow_nonneg (add_nonneg zero_le_one (ha t)) _
    · exact le_rfl
  | succ n ih =>
    intro t T
    show 0 ≤ (if gateQ (roots t) (pin t) T then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, ω t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  p t ^ T'.card * GCF2 roots pin a b p ω n (t + 1) T'
                else 0))
      else 0)
    split_ifs
    · refine mul_nonneg (pow_nonneg (add_nonneg zero_le_one (ha t)) _)
        (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (hb t)) _)
          (mul_nonneg (Finset.prod_nonneg fun x _ => hω0 t x)
            (Finset.sum_nonneg fun T' _ => ?_)))
      split_ifs
      · exact mul_nonneg (pow_nonneg (hp t) _) (ih (t + 1) T')
      · exact le_rfl
    · exact le_rfl

theorem GCF2_le_hor (N : ℕ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hp : ∀ t, 0 ≤ p t)
    (hω0 : ∀ t x, 0 ≤ ω t x) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ S t x) (hR0 : ∀ n t, 0 ≤ Rr n t) (hRZ : ∀ t, 1 ≤ Rr 0 t)
    (hU1 : ∀ t x c, 1 ≤ U t x c)
    (hUfull : ∀ t (T : Finset Site), gateQ (roots t) (pin t) T → ∀ c ∈ kids (T ∪ roots t),
      ∃ x ∈ T ∪ roots t, c ∈ kids {x} ∧ 1 + p t * S (t + 1) c ≤ U t x c)
    (hRS : ∀ n t, (∏ x ∈ roots t, ∏ c ∈ kids {x}, U t x c) * Rr n (t + 1) ≤ Rr (n + 1) t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x)
    (hPin : ∀ t x, t < N → x ∉ roots t → pin t x →
      bumpA (b t) (roots t) x * (ω t x * ∏ c ∈ kids {x}, U t x c) ≤ S t x)
    (hEv : ∀ t x, t < N → x ∉ roots t → ¬ pin t x → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, U t x c ≤ S t x)
    (hGen : ∀ t x, t < N → x ∉ roots t → ¬ pin t x → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, U t x c) - 1 ≤ S t x) :
    ∀ (n t : ℕ) (T : Finset Site), t + n ≤ N →
      GCF2 roots pin a b p ω n t T ≤ Rr n t * ∏ x ∈ T, S t x := by
  have hSP : ∀ t (Y : Finset Site), 0 ≤ ∏ x ∈ Y, S t x :=
    fun t Y => Finset.prod_nonneg fun x _ => hS0 t x
  have ha1 : ∀ t, 0 ≤ 1 + a t := fun t => add_nonneg zero_le_one (ha t)
  have hb1 : ∀ t, 0 ≤ 1 + b t := fun t => add_nonneg zero_le_one (hb t)
  intro n
  induction n with
  | zero =>
    intro t T _
    show (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0) ≤ Rr 0 t * ∏ x ∈ T, S t x
    split_ifs with hT
    · have e : T ∩ roots t = T := Finset.inter_eq_left.mpr hT
      rw [e, ← Finset.prod_const]
      exact le_trans (Finset.prod_le_prod (fun _ _ => ha1 t) (fun x hx => hHit t x (hT hx)))
        (le_mul_of_one_le_left (hSP t T) (hRZ t))
    · exact mul_nonneg (hR0 0 t) (hSP t T)
  | succ n ih =>
    intro t T hN
    show (if gateQ (roots t) (pin t) T then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, ω t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  p t ^ T'.card * GCF2 roots pin a b p ω n (t + 1) T'
                else 0))
      else 0) ≤ Rr (n + 1) t * ∏ x ∈ T, S t x
    split_ifs with hgate
    · set R := roots t with hR
      have hp0 : 0 ≤ p t := hp t
      set Z := T ∪ R with hZ
      set N := T.filter (fun x => ¬ inEv R T x) with hNdef
      have hNT : N ⊆ T := Finset.filter_subset _ _
      have hNmem : ∀ x, x ∈ N ↔ x ∈ T ∧ ¬ inEv R T x := fun x => Finset.mem_filter
      have hNR : ∀ x ∈ N, x ∉ R := fun x hx hxR =>
        ((hNmem x).mp hx).2 (Or.inl hxR)
      have hNZ : N ⊆ Z := fun x hx => Finset.mem_union_left _ (hNT hx)
      have hfac : ∀ c, 1 ≤ 1 + p t * S (t + 1) c := fun c =>
        le_add_of_nonneg_right (mul_nonneg hp0 (hS0 (t + 1) c))
      have hk1 : ∀ x, 1 ≤ ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) :=
        fun x => one_le_prod_or _ _ fun c _ => hfac c
      have hU1' : ∀ x c, 1 ≤ U t x c := fun x c => hU1 t x c
      have hKU1 : ∀ x, 1 ≤ ∏ c ∈ kids {x}, U t x c :=
        fun x => one_le_prod_or _ _ fun c _ => hU1' x c
      have hKU0 : ∀ x, 0 ≤ ∏ c ∈ kids {x}, U t x c :=
        fun x => le_trans zero_le_one (hKU1 x)
      have hcovZ : ∀ c ∈ kids Z, ∃ x ∈ Z, c ∈ kids {x} ∧ 1 + p t * S (t + 1) c ≤ U t x c :=
        fun c hc => hUfull t T hgate c hc
      have hND : ∀ x ∈ N, ∀ y ∈ Z, y ∉ N → Disjoint (kids {x}) (kids {y}) := by
        intro x hx y hy hyN
        have hxn := (hNmem x).mp hx
        refine kids_single_disjoint (fun h => hyN (h ▸ hx)) ?_ ?_
        · intro h
          exact hxn.2 (Or.inr (Or.inl (h ▸ hy)))
        · intro h
          exact hxn.2 (Or.inr (Or.inr ⟨y, hy, h⟩))
      have hNN : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint (kids {x}) (kids {y}) := by
        intro x hx y hy hne
        have hxn := (hNmem x).mp hx
        refine kids_single_disjoint hne ?_ ?_
        · intro h
          exact hxn.2 (Or.inr (Or.inl (h ▸ hNZ hy)))
        · intro h
          exact hxn.2 (Or.inr (Or.inr ⟨y, hNZ hy, h⟩))
      set K0 := kids (Z \ N) with hK0
      have hKZ : kids Z = K0 ∪ N.biUnion (fun x => kids {x}) := by
        have e1 : Z = (Z \ N) ∪ N := (Finset.sdiff_union_of_subset hNZ).symm
        have e2 : kids Z = kids (Z \ N) ∪ kids N := by
          conv_lhs => rw [e1]
          exact kids_union _ _
        rw [e2, kids_eq_biUnion N]
      have hdis1 : ∀ x ∈ N, Disjoint (kids {x}) K0 := by
        intro x hx
        rw [hK0, kids_eq_biUnion (Z \ N), Finset.disjoint_biUnion_right]
        intro y hy
        exact hND x hx y (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
      have hcover : ∀ T' : Finset Site, coreOK R T T' ↔ ∀ x ∈ N, ∃ c ∈ T', c ∈ kids {x} := by
        intro T'
        constructor
        · intro hc x hx
          have hxn := (hNmem x).mp hx
          rcases hc x hxn.1 with h | ⟨c, hcT, b', hb'⟩
          · exact absurd h hxn.2
          · exact ⟨c, hcT, (mem_kids _ _).mpr ⟨x, Finset.mem_singleton_self x, b', hb'⟩⟩
        · intro h x hx
          by_cases hev : inEv R T x
          · exact Or.inl hev
          · obtain ⟨c, hcT, hck⟩ := h x ((hNmem x).mpr ⟨hx, hev⟩)
            obtain ⟨x', hx', b', hb'⟩ := (mem_kids _ _).mp hck
            rw [Finset.mem_singleton] at hx'
            subst hx'
            exact Or.inr ⟨c, hcT, b', hb'⟩
      -- step A : the sum over justified kid sets
      have hA : ∑ T' ∈ (kids Z).powerset,
          (if coreOK R T T' then p t ^ T'.card * GCF2 roots pin a b p ω n (t + 1) T' else 0) ≤
          Rr n (t + 1) *
            ((∏ c ∈ K0, (1 + p t * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1)) := by
        have hcv := sum_cover_or (fun c => p t * S (t + 1) c) (fun x => kids {x}) N K0 hdis1 hNN
        beta_reduce at hcv
        rw [← hKZ] at hcv
        rw [← hcv, Finset.mul_sum]
        refine Finset.sum_le_sum fun T' _ => ?_
        by_cases hc : coreOK R T T'
        · rw [if_pos hc, if_pos ((hcover T').mp hc)]
          have e : ∏ c ∈ T', (p t * S (t + 1) c) = p t ^ T'.card * ∏ c ∈ T', S (t + 1) c := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
          rw [e, ← mul_assoc, mul_comm (Rr n (t + 1)) (p t ^ T'.card), mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih (t + 1) T' (by omega)) (pow_nonneg hp0 _)
        · rw [if_neg hc, if_neg (fun h => hc ((hcover T').mpr h)), mul_zero]
      -- step B : the kids of the event sites, each through a dominating present parent
      have hGZ : Z \ N = R ∪ ((T \ R) \ N) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, hZ]
        constructor
        · rintro ⟨hx | hx, hxn⟩
          · by_cases hxR : x ∈ R
            · exact Or.inl hxR
            · exact Or.inr ⟨⟨hx, hxR⟩, hxn⟩
          · exact Or.inl hx
        · rintro (hx | ⟨⟨hx, _⟩, hxn⟩)
          · refine ⟨Or.inr hx, fun hxn => hNR x hxn hx⟩
          · exact ⟨Or.inl hx, hxn⟩
      have hGdisj : Disjoint R ((T \ R) \ N) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).2 hx
      have hB : ∏ c ∈ K0, (1 + p t * S (t + 1) c) ≤
          (∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) *
            ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c := by
        calc ∏ c ∈ K0, (1 + p t * S (t + 1) c)
            ≤ ∏ x ∈ Z \ N, ∏ c ∈ kids {x}, U t x c := by
              rw [hK0, kids_eq_biUnion (Z \ N)]
              refine prod_biUnion_le_cover_or (Z \ N) (fun x => kids {x}) _ (fun x c => U t x c)
                (fun x c => hU1' x c) (fun c => le_trans zero_le_one (hfac c)) fun c hc => ?_
              obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.mp hc
              have hyZ : y ∈ Z := (Finset.mem_sdiff.mp hy).1
              have hyN : y ∉ N := (Finset.mem_sdiff.mp hy).2
              have hcZ : c ∈ kids Z := by
                rw [kids_eq_biUnion Z]
                exact Finset.mem_biUnion.mpr ⟨y, hyZ, hcy⟩
              obtain ⟨x, hxZ, hcx, hle⟩ := hcovZ c hcZ
              refine ⟨x, Finset.mem_sdiff.mpr ⟨hxZ, fun hxN => ?_⟩, hcx, hle⟩
              exact Finset.disjoint_left.mp (hND x hxN y hyZ hyN) hcx hcy
          _ = (∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) *
                ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c := by
              rw [hGZ, Finset.prod_union hGdisj]
      -- the kids of a generic node have no other present parent
      have hKfU : ∀ x ∈ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) ≤ ∏ c ∈ kids {x}, U t x c := by
        intro x hx
        refine Finset.prod_le_prod (fun c _ => le_trans zero_le_one (hfac c)) fun c hc => ?_
        have hcZ : c ∈ kids Z := by
          rw [kids_eq_biUnion Z]
          exact Finset.mem_biUnion.mpr ⟨x, hNZ hx, hc⟩
        obtain ⟨y, hyZ, hcy, hle⟩ := hcovZ c hcZ
        have hyx : y = x := by
          by_contra hne
          by_cases hyN : y ∈ N
          · exact Finset.disjoint_left.mp (hNN x hx y hyN (fun h => hne h.symm)) hc hcy
          · exact Finset.disjoint_left.mp (hND x hx y hyZ hyN) hc hcy
        subst hyx
        exact hle
      -- step C : rewards
      have hD1 : (1 + a t) ^ (T ∩ R).card ≤ ∏ x ∈ T ∩ R, S t x := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => ha1 t)
          (fun x hx => hHit t x (Finset.mem_inter.mp hx).2)
      have hD2 : (1 + b t) ^ rootPairs R T ≤ ∏ y ∈ T \ R, bumpA (b t) R y :=
        rootPairs_le_bumpA (b t) (hb t) R T (hroot1 t)
      have hNsub : N ⊆ T \ R := fun x hx => Finset.mem_sdiff.mpr ⟨hNT hx, hNR x hx⟩
      have hNnrp : ∀ x ∈ N, ¬ (sh x ∈ R ∨ ∃ y ∈ R, sh y = x) := by
        intro x hx h
        have hxn := (hNmem x).mp hx
        rcases h with h | ⟨y, hy, hyx⟩
        · exact hxn.2 (Or.inr (Or.inl (Finset.mem_union_right _ h)))
        · exact hxn.2 (Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hy, hyx⟩))
      have hbump1 : ∀ x ∈ N, bumpA (b t) R x = 1 := by
        intro x hx
        unfold bumpA
        rw [if_neg (hNnrp x hx)]
      have hbN : ∏ y ∈ N, bumpA (b t) R y = 1 :=
        Finset.prod_eq_one hbump1
      have hbsplit : ∏ y ∈ T \ R, bumpA (b t) R y =
          (∏ y ∈ (T \ R) \ N, bumpA (b t) R y) := by
        rw [← Finset.prod_sdiff hNsub, hbN, mul_one]
      have hOE : ordNodes R T ⊆ (T \ R) \ N := by
        intro x hx
        obtain ⟨hxT, hxR, _⟩ := mem_ordNodes.1 hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxT, hxR⟩,
          fun hxN => ((hNmem x).mp hxN).2 (inEv_of_mem_ordNodes hx)⟩
      obtain ⟨wO, hwO1, hwO2⟩ : ∃ wO : Site → A,
          (∀ x ∈ ordNodes R T, wO x = ω t x) ∧ (∀ x, x ∉ ordNodes R T → wO x = 1) :=
        ⟨fun x => if x ∈ ordNodes R T then ω t x else 1,
          fun x hx => if_pos hx, fun x hx => if_neg hx⟩
      have hwO0 : ∀ x, 0 ≤ wO x := by
        intro x
        by_cases hx : x ∈ ordNodes R T
        · rw [hwO1 x hx]; exact hω0 t x
        · rw [hwO2 x hx]; exact zero_le_one
      have hωE : ∏ x ∈ ordNodes R T, ω t x = ∏ x ∈ (T \ R) \ N, wO x :=
        (Finset.prod_congr rfl (fun x hx => (hwO1 x hx).symm)).trans
          (Finset.prod_subset hOE (fun x _ hx => hwO2 x hx))
      have hEvR : ∀ x ∈ (T \ R) \ N,
          bumpA (b t) R x * wO x * ∏ c ∈ kids {x}, U t x c ≤ S t x := by
        intro x hx
        have h1 := Finset.mem_sdiff.mp hx
        have h2 := Finset.mem_sdiff.mp h1.1
        have hev : inEv R T x := by
          by_contra hne
          exact h1.2 ((hNmem x).mpr ⟨h2.1, hne⟩)
        have hgx := hgate.1 x h2.1 h2.2
        by_cases hxO : x ∈ ordNodes R T
        · rw [hwO1 x hxO, mul_assoc]
          exact hPin t x (by omega) h2.2 (hgx.mp hxO)
        · have hrp := (event_cases h2.1 h2.2 hev).resolve_left hxO
          have hbx : bumpA (b t) R x = 1 + b t := by
            unfold bumpA
            rw [if_pos hrp]
          rw [hbx, hwO2 x hxO, mul_one]
          exact hEv t x (by omega) h2.2 (fun h => hxO (hgx.mpr h)) hrp
      have hGenN : ∀ x ∈ N, (∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1 ≤ S t x := by
        intro x hx
        have hxn := (hNmem x).mp hx
        refine le_trans (sub_le_sub_right (hKfU x hx) 1) ?_
        exact hGen t x (by omega) (hNR x hx)
          (fun h => hxn.2 (inEv_of_mem_ordNodes ((hgate.1 x hxn.1 (hNR x hx)).mpr h)))
          (hNnrp x hx)
      -- assemble
      have hCn : 0 ≤ Rr n (t + 1) := hR0 n (t + 1)
      have hG0 : 0 ≤ ∏ x ∈ R, ∏ c ∈ kids {x}, U t x c :=
        Finset.prod_nonneg fun x _ => hKU0 x
      have hsplit : ∏ x ∈ T, S t x = (∏ x ∈ T ∩ R, S t x) * ∏ x ∈ T \ R, S t x :=
        (Finset.prod_inter_mul_prod_sdiff T R (fun x => S t x)).symm
      have hSsplit : ∏ x ∈ T \ R, S t x =
          (∏ x ∈ (T \ R) \ N, S t x) * ∏ x ∈ N, S t x :=
        (Finset.prod_sdiff hNsub (f := fun x => S t x)).symm
      have hkE : 0 ≤ ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c :=
        Finset.prod_nonneg fun x _ => hKU0 x
      have hgN : 0 ≤ ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1) :=
        Finset.prod_nonneg fun x _ => sub_nonneg.mpr (hk1 x)
      have hwE : 0 ≤ ∏ x ∈ (T \ R) \ N, wO x := Finset.prod_nonneg fun x _ => hwO0 x
      have hbu0 : ∀ x, 0 ≤ bumpA (b t) R x := fun x =>
        le_trans zero_le_one (one_le_bumpA (hb t) R x)
      have hEprod : (∏ y ∈ (T \ R) \ N, bumpA (b t) R y) * (∏ x ∈ (T \ R) \ N, wO x) *
          (∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c) *
          (∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1)) ≤
          ∏ x ∈ T \ R, S t x := by
        rw [hSsplit, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine mul_le_mul ?_ ?_ hgN (Finset.prod_nonneg fun x _ => hS0 t x)
        · exact Finset.prod_le_prod (fun x _ => mul_nonneg
            (mul_nonneg (hbu0 x) (hwO0 x)) (hKU0 x)) hEvR
        · exact Finset.prod_le_prod (fun x hx => sub_nonneg.mpr (hk1 x)) hGenN
      have hC1 : (1 + b t) ^ rootPairs R T *
          ((∏ x ∈ ordNodes R T, ω t x) *
            ∑ T' ∈ (kids Z).powerset,
              (if coreOK R T T' then p t ^ T'.card * GCF2 roots pin a b p ω n (t + 1) T'
                else 0)) ≤
          (∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) * Rr n (t + 1) *
            ∏ x ∈ T \ R, S t x := by
        have hs : ∑ T' ∈ (kids Z).powerset,
            (if coreOK R T T' then p t ^ T'.card * GCF2 roots pin a b p ω n (t + 1) T'
              else 0) ≤
            Rr n (t + 1) * ((∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) *
              ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1))) := by
          refine le_trans hA (mul_le_mul_of_nonneg_left ?_ hCn)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hB hgN
        have hpow : (1 + b t) ^ rootPairs R T ≤ ∏ y ∈ (T \ R) \ N, bumpA (b t) R y := by
          rw [← hbsplit]; exact hD2
        have hpow0 : 0 ≤ (1 + b t) ^ rootPairs R T := pow_nonneg (hb1 t) _
        have hRHS0 : 0 ≤ Rr n (t + 1) * ((∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) *
              ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1))) :=
          mul_nonneg hCn (mul_nonneg hG0 (mul_nonneg hkE hgN))
        rw [hωE]
        calc (1 + b t) ^ rootPairs R T *
              ((∏ x ∈ (T \ R) \ N, wO x) *
                ∑ T' ∈ (kids Z).powerset,
                  (if coreOK R T T' then p t ^ T'.card * GCF2 roots pin a b p ω n (t + 1) T'
                    else 0))
            ≤ (1 + b t) ^ rootPairs R T *
              ((∏ x ∈ (T \ R) \ N, wO x) *
                (Rr n (t + 1) * ((∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) *
                  ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c) *
                  ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hwE) hpow0
          _ ≤ (∏ y ∈ (T \ R) \ N, bumpA (b t) R y) *
              ((∏ x ∈ (T \ R) \ N, wO x) *
                (Rr n (t + 1) * ((∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) *
                  ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c) *
                  ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1))))) :=
              mul_le_mul_of_nonneg_right hpow (mul_nonneg hwE hRHS0)
          _ = (∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) * Rr n (t + 1) *
                ((∏ y ∈ (T \ R) \ N, bumpA (b t) R y) *
                (∏ x ∈ (T \ R) \ N, wO x) *
                (∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, U t x c) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1)) := by ring
          _ ≤ (∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) * Rr n (t + 1) *
                ∏ x ∈ T \ R, S t x :=
              mul_le_mul_of_nonneg_left hEprod (mul_nonneg hG0 hCn)
      calc (1 + a t) ^ (T ∩ R).card *
            ((1 + b t) ^ rootPairs R T *
              ((∏ x ∈ ordNodes R T, ω t x) *
                ∑ T' ∈ (kids Z).powerset,
                  (if coreOK R T T' then p t ^ T'.card * GCF2 roots pin a b p ω n (t + 1) T'
                    else 0)))
          ≤ (1 + a t) ^ (T ∩ R).card *
              ((∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) * Rr n (t + 1) *
                ∏ x ∈ T \ R, S t x) :=
            mul_le_mul_of_nonneg_left hC1 (pow_nonneg (ha1 t) _)
        _ ≤ (∏ x ∈ T ∩ R, S t x) *
              ((∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) * Rr n (t + 1) *
                ∏ x ∈ T \ R, S t x) :=
            mul_le_mul_of_nonneg_right hD1
              (mul_nonneg (mul_nonneg hG0 hCn) (Finset.prod_nonneg fun x _ => hS0 t x))
        _ = (∏ x ∈ R, ∏ c ∈ kids {x}, U t x c) * Rr n (t + 1) *
              ∏ x ∈ T, S t x := by
            rw [hsplit]
            ring
        _ ≤ Rr (n + 1) t * ∏ x ∈ T, S t x :=
            mul_le_mul_of_nonneg_right (hRS n t) (hSP t T)
    · exact mul_nonneg (hR0 (n + 1) t) (hSP t T)

end GF
end OrdRing

#print axioms prod_biUnion_le_cover_or
#print axioms GCF2_le_hor
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
