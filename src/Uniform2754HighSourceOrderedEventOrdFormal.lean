import Uniform2754HighSourceOrderedEventOrdScalar
/-!
The pinned core sum over an ordered commutative ring, and its product supersolution
(clyde-highdeep).  No `sorry`.  Additive.  Imports `...OrdScalar`.

Everything here is `GCs_le` / `GCf_le` with the rationals replaced by an ordered commutative ring
`A`, so that the same proof can be run on set functions (labels).

* `one_le_prod_or`, `prod_biUnion_le_or`, `sum_powerset_prod_or`, `sum_cover_or`,
  `rootPairs_le_card`, `bumpA`, `rootPairs_le_bumpA` : the helpers over `A`.
* `gateP R pin T` : off the roots, the ordinary-paired nodes of `T` are exactly its pinned nodes.
* `GCF` : the core sum under the gate `gateP`, with a factor `ω t x` on every ordinary-paired node.
* `GCF_le_hor`, `GCF_le` : with `K t x = prod_(kids of x) (1 + p * S (t+1))` and a root potential `Rr` with
  `1 <= Rr 0 t` and `(prod_(roots t) K) * Rr n (t+1) <= Rr (n+1) t`:
  roots `1 + a <= S`; pinned non-roots `bumpA * (ω * K) <= S`; unpinned root partners
  `(1+b) * K <= S`; other unpinned non-roots `K - 1 <= S`; then
  `GCF n t T <= Rr n t * prod_(x in T) S t x`.  In `GCF_le_hor` the three non-root conditions are
  needed only at dates `t < N` and the bound is for `t + n <= N`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section

section OrdRing
variable {A : Type} [CommRing A] [PartialOrder A] [IsOrderedRing A]

theorem one_le_prod_or {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → A) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_biUnion_le_or {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → Finset Site)
    (f : Site → A) (hf : ∀ c, 1 ≤ f c) :
    ∏ c ∈ s.biUnion g, f c ≤ ∏ x ∈ s, ∏ c ∈ g x, f c := by
  have hf0 : ∀ c, 0 ≤ f c := fun c => le_trans zero_le_one (hf c)
  induction s using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, Finset.prod_empty, Finset.prod_empty]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have e := Finset.prod_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have h2 : 1 ≤ ∏ c ∈ g a ∩ s.biUnion g, f c := one_le_prod_or _ _ fun i _ => hf i
    have h3 : 0 ≤ ∏ c ∈ g a ∪ s.biUnion g, f c := Finset.prod_nonneg fun i _ => hf0 i
    have h1 : ∏ c ∈ g a ∪ s.biUnion g, f c ≤ (∏ c ∈ g a, f c) * ∏ c ∈ s.biUnion g, f c := by
      rw [← e]
      exact le_mul_of_one_le_right h3 h2
    exact le_trans h1 (mul_le_mul_of_nonneg_left ih (Finset.prod_nonneg fun i _ => hf0 i))

section Cover
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] (w : α → A) (B : ι → Finset α)

theorem sum_powerset_prod_or (K : Finset α) :
    ∑ T ∈ K.powerset, ∏ c ∈ T, w c = ∏ c ∈ K, (1 + w c) := by
  have h := Finset.prod_add w (fun _ => (1 : A)) K
  have e : ∏ c ∈ K, (1 + w c) = ∏ c ∈ K, (w c + 1) :=
    Finset.prod_congr rfl fun c _ => by ring
  rw [e, h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_const_one, mul_one]

theorem sum_cover_or :
    ∀ (N : Finset ι) (K0 : Finset α), (∀ x ∈ N, Disjoint (B x) K0) →
      (∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint (B x) (B y)) →
      ∑ T ∈ (K0 ∪ N.biUnion B).powerset,
          (if ∀ x ∈ N, ∃ c ∈ T, c ∈ B x then ∏ c ∈ T, w c else 0) =
        (∏ c ∈ K0, (1 + w c)) * ∏ x ∈ N, ((∏ c ∈ B x, (1 + w c)) - 1) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro K0 _ _
    simp only [Finset.biUnion_empty, Finset.union_empty, Finset.prod_empty, mul_one]
    have e : ∀ T ∈ K0.powerset,
        (if ∀ x ∈ (∅ : Finset ι), ∃ c ∈ T, c ∈ B x then ∏ c ∈ T, w c else 0) = ∏ c ∈ T, w c := by
      intro T _
      rw [if_pos (fun x hx => absurd hx (Finset.notMem_empty x))]
    rw [Finset.sum_congr rfl e]
    exact sum_powerset_prod_or w K0
  | insert x N0 hx ih =>
    intro K0 hK0 hBB
    have hK0' : ∀ y ∈ N0, Disjoint (B y) K0 := fun y hy => hK0 y (Finset.mem_insert_of_mem hy)
    have hBB' : ∀ y ∈ N0, ∀ z ∈ N0, y ≠ z → Disjoint (B y) (B z) := fun y hy z hz hyz =>
      hBB y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hyz
    have hxK0 : Disjoint (B x) K0 := hK0 x (Finset.mem_insert_self x N0)
    have hxN0 : Disjoint (B x) (N0.biUnion B) := by
      rw [Finset.disjoint_biUnion_right]
      intro y hy
      exact hBB x (Finset.mem_insert_self x N0) y (Finset.mem_insert_of_mem hy)
        (fun h => hx (h ▸ hy))
    -- the two index sets
    set R : Finset α := K0 ∪ N0.biUnion B with hR
    set K : Finset α := K0 ∪ (insert x N0).biUnion B with hK
    have hKe : K = (K0 ∪ B x) ∪ N0.biUnion B := by
      rw [hK, Finset.biUnion_insert]
      ext c
      simp only [Finset.mem_union]
      tauto
    have hRx : Disjoint (B x) R := by
      rw [hR, Finset.disjoint_union_right]
      exact ⟨hxK0, hxN0⟩
    have hKR : ∀ T, T ⊆ K ∧ (∀ c ∈ T, c ∉ B x) ↔ T ⊆ R := by
      intro T
      constructor
      · rintro ⟨hT, hn⟩ c hc
        have h1 := hT hc
        rw [hKe, Finset.mem_union, Finset.mem_union] at h1
        rw [hR, Finset.mem_union]
        rcases h1 with (h | h) | h
        · exact Or.inl h
        · exact absurd h (hn c hc)
        · exact Or.inr h
      · intro hT
        refine ⟨fun c hc => ?_, fun c hc hb => ?_⟩
        · have h1 := hT hc
          rw [hR, Finset.mem_union] at h1
          rw [hKe, Finset.mem_union, Finset.mem_union]
          rcases h1 with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · exact Finset.disjoint_left.mp hRx hb (hT hc)
    -- first term: no condition on x, block x moved into the free part
    have hA := ih (K0 ∪ B x)
      (fun y hy => by
        rw [Finset.disjoint_union_right]
        refine ⟨hK0' y hy, ?_⟩
        exact (hBB x (Finset.mem_insert_self x N0) y (Finset.mem_insert_of_mem hy)
          (fun h => hx (h ▸ hy))).symm)
      hBB'
    have hB := ih K0 hK0' hBB'
    rw [← hKe] at hA
    -- decompose the indicator
    have hind : ∀ T : Finset α,
        (if ∀ y ∈ insert x N0, ∃ c ∈ T, c ∈ B y then ∏ c ∈ T, w c else 0) =
          (if ∀ y ∈ N0, ∃ c ∈ T, c ∈ B y then ∏ c ∈ T, w c else 0) -
          (if (∀ y ∈ N0, ∃ c ∈ T, c ∈ B y) ∧ (∀ c ∈ T, c ∉ B x) then ∏ c ∈ T, w c else 0) := by
      intro T
      by_cases h0 : ∀ y ∈ N0, ∃ c ∈ T, c ∈ B y
      · by_cases h1 : ∃ c ∈ T, c ∈ B x
        · have hall : ∀ y ∈ insert x N0, ∃ c ∈ T, c ∈ B y := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact h1
            · exact h0 y hy
          have hn : ¬ ((∀ c ∈ T, c ∉ B x)) := by
            intro hh
            obtain ⟨c, hc, hcb⟩ := h1
            exact hh c hc hcb
          rw [if_pos hall, if_pos h0, if_neg (fun h => hn h.2)]
          ring
        · have hn : ∀ c ∈ T, c ∉ B x := by
            intro c hc hcb
            exact h1 ⟨c, hc, hcb⟩
          have hall : ¬ ∀ y ∈ insert x N0, ∃ c ∈ T, c ∈ B y := by
            intro hh
            exact h1 (hh x (Finset.mem_insert_self x N0))
          rw [if_neg hall, if_pos h0, if_pos ⟨h0, hn⟩]
          ring
      · have hall : ¬ ∀ y ∈ insert x N0, ∃ c ∈ T, c ∈ B y := by
          intro hh
          exact h0 (fun y hy => hh y (Finset.mem_insert_of_mem hy))
        rw [if_neg hall, if_neg h0, if_neg (fun h => h0 h.1)]
        ring
    rw [Finset.sum_congr rfl (fun T _ => hind T), Finset.sum_sub_distrib]
    -- the second sum is the sum over `R`
    have hsec : ∑ T ∈ K.powerset,
        (if (∀ y ∈ N0, ∃ c ∈ T, c ∈ B y) ∧ (∀ c ∈ T, c ∉ B x) then ∏ c ∈ T, w c else 0) =
        ∑ T ∈ R.powerset, (if ∀ y ∈ N0, ∃ c ∈ T, c ∈ B y then ∏ c ∈ T, w c else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not K.powerset (fun T => ∀ c ∈ T, c ∉ B x)]
      have hz : ∑ T ∈ K.powerset.filter (fun T => ¬ ∀ c ∈ T, c ∉ B x),
          (if (∀ y ∈ N0, ∃ c ∈ T, c ∈ B y) ∧ (∀ c ∈ T, c ∉ B x) then ∏ c ∈ T, w c else 0) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [Finset.mem_filter] at hT
        rw [if_neg (fun h => hT.2 h.2)]
      rw [hz, add_zero]
      have hfe : K.powerset.filter (fun T => ∀ c ∈ T, c ∉ B x) = R.powerset := by
        ext T
        rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
        exact hKR T
      rw [hfe]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hn : ∀ c ∈ T, c ∉ B x := fun c hc hb =>
        Finset.disjoint_left.mp hRx hb ((Finset.mem_powerset.mp hT) hc)
      by_cases h0 : ∀ y ∈ N0, ∃ c ∈ T, c ∈ B y
      · rw [if_pos ⟨h0, hn⟩, if_pos h0]
      · rw [if_neg (fun h => h0 h.1), if_neg h0]
    rw [hsec, hA, hB, Finset.prod_insert hx, Finset.prod_union hxK0.symm]
    ring

end Cover

/-- The root pairs are counted by the root partners outside the roots. -/
theorem rootPairs_le_card (R Y : Finset Site) (hR : R.card ≤ 1) :
    rootPairs R Y ≤ ((Y \ R).filter fun y => sh y ∈ R ∨ ∃ z ∈ R, sh z = y).card := by
  have h := rootPairs_le_bump (1 : ℚ) zero_le_one R Y hR
  have hb : ∀ y, bumpS (1 : ℚ) R y = if (sh y ∈ R ∨ ∃ z ∈ R, sh z = y) then 2 else 1 := by
    intro y
    unfold bumpS
    split_ifs <;> norm_num
  have e : ∏ y ∈ Y \ R, bumpS (1 : ℚ) R y =
      (2 : ℚ) ^ ((Y \ R).filter fun y => sh y ∈ R ∨ ∃ z ∈ R, sh z = y).card := by
    rw [Finset.prod_congr rfl (fun y _ => hb y), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
  rw [e] at h
  have h2 : (1 : ℚ) + 1 = 2 := by norm_num
  rw [h2] at h
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp h

/-- The reward of a bond to a root, over `A`. -/
def bumpA (b : A) (R : Finset Site) (x : Site) : A :=
  if sh x ∈ R ∨ ∃ y ∈ R, sh y = x then 1 + b else 1

theorem one_le_bumpA {b : A} (hb : 0 ≤ b) (R : Finset Site) (x : Site) : 1 ≤ bumpA b R x := by
  unfold bumpA
  split_ifs
  · exact le_add_of_nonneg_right hb
  · exact le_rfl

theorem rootPairs_le_bumpA (b : A) (hb : 0 ≤ b) (R Y : Finset Site) (hR : R.card ≤ 1) :
    (1 + b) ^ rootPairs R Y ≤ ∏ y ∈ Y \ R, bumpA b R y := by
  have e : ∏ y ∈ Y \ R, bumpA b R y =
      (1 + b) ^ ((Y \ R).filter fun y => sh y ∈ R ∨ ∃ z ∈ R, sh z = y).card := by
    unfold bumpA
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [e]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right hb) (rootPairs_le_card R Y hR)

/-- Off the roots, the ordinary-paired nodes of `T` are exactly its pinned nodes. -/
def gateP (R : Finset Site) (pin : Site → Prop) (T : Finset Site) : Prop :=
  ∀ x ∈ T, x ∉ R → (x ∈ ordNodes R T ↔ pin x)

/-- The pinned core sum over `A`. -/
def GCF (roots : ℕ → Finset Site) (pin : ℕ → Site → Prop) (a b p : ℕ → A) (ω : ℕ → Site → A) :
    ℕ → ℕ → Finset Site → A
  | 0, t, T => if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0
  | n + 1, t, T =>
      if gateP (roots t) (pin t) T then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, ω t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  p t ^ T'.card * GCF roots pin a b p ω n (t + 1) T'
                else 0))
      else 0

section GF
variable (roots : ℕ → Finset Site) (pin : ℕ → Site → Prop) {a b p : ℕ → A}
  (ω : ℕ → Site → A) (S : ℕ → Site → A) (Rr : ℕ → ℕ → A)

theorem GCF_nonneg (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hp : ∀ t, 0 ≤ p t)
    (hω0 : ∀ t x, 0 ≤ ω t x) :
    ∀ (n t : ℕ) (T : Finset Site), 0 ≤ GCF roots pin a b p ω n t T := by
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
    show 0 ≤ (if gateP (roots t) (pin t) T then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, ω t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  p t ^ T'.card * GCF roots pin a b p ω n (t + 1) T'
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

theorem GCF_le_hor (N : ℕ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hp : ∀ t, 0 ≤ p t)
    (hω0 : ∀ t x, 0 ≤ ω t x) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ S t x) (hR0 : ∀ n t, 0 ≤ Rr n t) (hRZ : ∀ t, 1 ≤ Rr 0 t)
    (hRS : ∀ n t, (∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) * Rr n (t + 1) ≤
      Rr (n + 1) t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x)
    (hPin : ∀ t x, t < N → x ∉ roots t → pin t x →
      bumpA (b t) (roots t) x * (ω t x * ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) ≤ S t x)
    (hEv : ∀ t x, t < N → x ∉ roots t → ¬ pin t x → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) ≤ S t x)
    (hGen : ∀ t x, t < N → x ∉ roots t → ¬ pin t x → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1 ≤ S t x) :
    ∀ (n t : ℕ) (T : Finset Site), t + n ≤ N →
      GCF roots pin a b p ω n t T ≤ Rr n t * ∏ x ∈ T, S t x := by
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
    show (if gateP (roots t) (pin t) T then
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, ω t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  p t ^ T'.card * GCF roots pin a b p ω n (t + 1) T'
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
      have hk0 : ∀ x, 0 ≤ ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) :=
        fun x => le_trans zero_le_one (hk1 x)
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
          (if coreOK R T T' then p t ^ T'.card * GCF roots pin a b p ω n (t + 1) T' else 0) ≤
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
      -- step B : products over the event sites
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
          (∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
            ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) := by
        calc ∏ c ∈ K0, (1 + p t * S (t + 1) c)
            ≤ ∏ x ∈ Z \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) := by
              rw [hK0, kids_eq_biUnion (Z \ N)]
              exact prod_biUnion_le_or _ _ _ hfac
          _ = (∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
                ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) := by
              rw [hGZ, Finset.prod_union hGdisj]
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
          bumpA (b t) R x * wO x * ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) ≤ S t x := by
        intro x hx
        have h1 := Finset.mem_sdiff.mp hx
        have h2 := Finset.mem_sdiff.mp h1.1
        have hev : inEv R T x := by
          by_contra hne
          exact h1.2 ((hNmem x).mpr ⟨h2.1, hne⟩)
        have hgx := hgate x h2.1 h2.2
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
        exact hGen t x (by omega) (hNR x hx)
          (fun h => hxn.2 (inEv_of_mem_ordNodes ((hgate x hxn.1 (hNR x hx)).mpr h)))
          (hNnrp x hx)
      -- assemble
      have hCn : 0 ≤ Rr n (t + 1) := hR0 n (t + 1)
      have hG0 : 0 ≤ ∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) :=
        Finset.prod_nonneg fun x _ => hk0 x
      have hsplit : ∏ x ∈ T, S t x = (∏ x ∈ T ∩ R, S t x) * ∏ x ∈ T \ R, S t x :=
        (Finset.prod_inter_mul_prod_sdiff T R (fun x => S t x)).symm
      have hSsplit : ∏ x ∈ T \ R, S t x =
          (∏ x ∈ (T \ R) \ N, S t x) * ∏ x ∈ N, S t x :=
        (Finset.prod_sdiff hNsub (f := fun x => S t x)).symm
      have hkE : 0 ≤ ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) :=
        Finset.prod_nonneg fun x _ => hk0 x
      have hgN : 0 ≤ ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1) :=
        Finset.prod_nonneg fun x _ => sub_nonneg.mpr (hk1 x)
      have hwE : 0 ≤ ∏ x ∈ (T \ R) \ N, wO x := Finset.prod_nonneg fun x _ => hwO0 x
      have hbu0 : ∀ x, 0 ≤ bumpA (b t) R x := fun x =>
        le_trans zero_le_one (one_le_bumpA (hb t) R x)
      have hEprod : (∏ y ∈ (T \ R) \ N, bumpA (b t) R y) * (∏ x ∈ (T \ R) \ N, wO x) *
          (∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
          (∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1)) ≤
          ∏ x ∈ T \ R, S t x := by
        rw [hSsplit, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine mul_le_mul ?_ ?_ hgN (Finset.prod_nonneg fun x _ => hS0 t x)
        · exact Finset.prod_le_prod (fun x _ => mul_nonneg
            (mul_nonneg (hbu0 x) (hwO0 x)) (hk0 x)) hEvR
        · exact Finset.prod_le_prod (fun x hx => sub_nonneg.mpr (hk1 x)) hGenN
      have hC1 : (1 + b t) ^ rootPairs R T *
          ((∏ x ∈ ordNodes R T, ω t x) *
            ∑ T' ∈ (kids Z).powerset,
              (if coreOK R T T' then p t ^ T'.card * GCF roots pin a b p ω n (t + 1) T'
                else 0)) ≤
          (∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) * Rr n (t + 1) *
            ∏ x ∈ T \ R, S t x := by
        have hs : ∑ T' ∈ (kids Z).powerset,
            (if coreOK R T T' then p t ^ T'.card * GCF roots pin a b p ω n (t + 1) T'
              else 0) ≤
            Rr n (t + 1) * ((∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
              ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1))) := by
          refine le_trans hA (mul_le_mul_of_nonneg_left ?_ hCn)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hB hgN
        have hpow : (1 + b t) ^ rootPairs R T ≤ ∏ y ∈ (T \ R) \ N, bumpA (b t) R y := by
          rw [← hbsplit]; exact hD2
        have hpow0 : 0 ≤ (1 + b t) ^ rootPairs R T := pow_nonneg (hb1 t) _
        have hRHS0 : 0 ≤ Rr n (t + 1) * ((∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
              ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1))) :=
          mul_nonneg hCn (mul_nonneg hG0 (mul_nonneg hkE hgN))
        rw [hωE]
        calc (1 + b t) ^ rootPairs R T *
              ((∏ x ∈ (T \ R) \ N, wO x) *
                ∑ T' ∈ (kids Z).powerset,
                  (if coreOK R T T' then p t ^ T'.card * GCF roots pin a b p ω n (t + 1) T'
                    else 0))
            ≤ (1 + b t) ^ rootPairs R T *
              ((∏ x ∈ (T \ R) \ N, wO x) *
                (Rr n (t + 1) * ((∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
                  ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
                  ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hwE) hpow0
          _ ≤ (∏ y ∈ (T \ R) \ N, bumpA (b t) R y) *
              ((∏ x ∈ (T \ R) \ N, wO x) *
                (Rr n (t + 1) * ((∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
                  ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
                  ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1))))) :=
              mul_le_mul_of_nonneg_right hpow (mul_nonneg hwE hRHS0)
          _ = (∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) * Rr n (t + 1) *
                ((∏ y ∈ (T \ R) \ N, bumpA (b t) R y) *
                (∏ x ∈ (T \ R) \ N, wO x) *
                (∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1)) := by ring
          _ ≤ (∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) * Rr n (t + 1) *
                ∏ x ∈ T \ R, S t x :=
              mul_le_mul_of_nonneg_left hEprod (mul_nonneg hG0 hCn)
      calc (1 + a t) ^ (T ∩ R).card *
            ((1 + b t) ^ rootPairs R T *
              ((∏ x ∈ ordNodes R T, ω t x) *
                ∑ T' ∈ (kids Z).powerset,
                  (if coreOK R T T' then p t ^ T'.card * GCF roots pin a b p ω n (t + 1) T'
                    else 0)))
          ≤ (1 + a t) ^ (T ∩ R).card *
              ((∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) * Rr n (t + 1) *
                ∏ x ∈ T \ R, S t x) :=
            mul_le_mul_of_nonneg_left hC1 (pow_nonneg (ha1 t) _)
        _ ≤ (∏ x ∈ T ∩ R, S t x) *
              ((∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) * Rr n (t + 1) *
                ∏ x ∈ T \ R, S t x) :=
            mul_le_mul_of_nonneg_right hD1
              (mul_nonneg (mul_nonneg hG0 hCn) (Finset.prod_nonneg fun x _ => hS0 t x))
        _ = (∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) * Rr n (t + 1) *
              ∏ x ∈ T, S t x := by
            rw [hsplit]
            ring
        _ ≤ Rr (n + 1) t * ∏ x ∈ T, S t x :=
            mul_le_mul_of_nonneg_right (hRS n t) (hSP t T)
    · exact mul_nonneg (hR0 (n + 1) t) (hSP t T)

theorem GCF_le (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hp : ∀ t, 0 ≤ p t)
    (hω0 : ∀ t x, 0 ≤ ω t x) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ S t x) (hR0 : ∀ n t, 0 ≤ Rr n t) (hRZ : ∀ t, 1 ≤ Rr 0 t)
    (hRS : ∀ n t, (∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) * Rr n (t + 1) ≤
      Rr (n + 1) t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x)
    (hPin : ∀ t x, x ∉ roots t → pin t x →
      bumpA (b t) (roots t) x * (ω t x * ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) ≤ S t x)
    (hEv : ∀ t x, x ∉ roots t → ¬ pin t x → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + p t * S (t + 1) c) ≤ S t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ pin t x → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + p t * S (t + 1) c)) - 1 ≤ S t x)
    (n t : ℕ) (T : Finset Site) :
    GCF roots pin a b p ω n t T ≤ Rr n t * ∏ x ∈ T, S t x :=
  GCF_le_hor roots pin ω S Rr (t + n) ha hb hp hω0 hroot1 hS0 hR0 hRZ hRS hHit
    (fun t x _ => hPin t x) (fun t x _ => hEv t x) (fun t x _ => hGen t x) n t T le_rfl

end GF
end OrdRing

#print axioms sum_cover_or
#print axioms rootPairs_le_bumpA
#print axioms GCF_le_hor
#print axioms GCF_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
