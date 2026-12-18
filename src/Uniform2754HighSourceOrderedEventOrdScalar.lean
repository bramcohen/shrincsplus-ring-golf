import Uniform2754HighSourceOrderedEventOrdPin
/-!
The ungated core sum with a node weight on the ordinary-paired nodes, and its pointwise
supersolution (clyde-highdeep).  No `sorry`.  Additive.  Imports `...OrdPin`.

* `GCf` : `GCs` without the gate `ordPairs = 0`; every node of `ordNodes (roots t) T` carries a
  factor `ω t x` instead.
* `event_cases` : an event node of `T` outside the roots is in `ordNodes` or is a partner of a root.
* `GCf_le` : for site weights `S >= 0` with `1 + a <= S` on roots and, off the roots, with
  `K t x = prod_(kids of x) (1 + pp * S (t+1))`,
  root partners: `(1+b) * K <= S` and `(1+b) * (ω * K) <= S`;
  other sites: `K - 1 <= S` and `ω * K <= S`;
  `GCf n t T <= Cg Γ n t * prod_(x in T) S t x`.
* `GC_le_GCf` : if `(1+b)^ordPairs <= prod_(ordNodes) ω` at every date and slice then `GC <= GCf`.
* `ordPairs_le_card_ordNodes`, `pow_ordPairs_le_prod` : `ω = 1 + b` satisfies that condition.
* `GC_le_of_ord` : the two combined, `GC n t T <= Cg Γ n t * prod_(x in T) S t x`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The ungated core sum with a weight `ω t x` on every ordinary-paired node. -/
def GCf (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (ω : ℕ → Site → ℚ) :
    ℕ → ℕ → Finset Site → ℚ
  | 0, t, T => if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0
  | n + 1, t, T =>
      (1 + a t) ^ (T ∩ roots t).card *
        ((1 + b t) ^ rootPairs (roots t) T *
          ((∏ x ∈ ordNodes (roots t) T, ω t x) *
            ∑ T' ∈ (kids (T ∪ roots t)).powerset,
              if coreOK (roots t) T T' then
                pp q r F t ^ T'.card * GCf q r F roots a b ω n (t + 1) T'
              else 0))

/-- An event node outside the roots is ordinary-paired or a partner of a root. -/
theorem event_cases {R T : Finset Site} {x : Site} (hxT : x ∈ T) (hxR : x ∉ R)
    (hev : inEv R T x) : x ∈ ordNodes R T ∨ (sh x ∈ R ∨ ∃ y ∈ R, sh y = x) := by
  rcases hev with h | h | ⟨y, hy, hyx⟩
  · exact absurd h hxR
  · by_cases hsR : sh x ∈ R
    · exact Or.inr (Or.inl hsR)
    · have hsT : sh x ∈ T := (Finset.mem_union.mp h).resolve_right hsR
      exact Or.inl (mem_ordNodes.2 ⟨hxT, hxR, Or.inl ⟨hsT, hsR⟩⟩)
  · by_cases hyR : y ∈ R
    · exact Or.inr (Or.inr ⟨y, hyR, hyx⟩)
    · have hyT : y ∈ T := (Finset.mem_union.mp hy).resolve_right hyR
      exact Or.inl (mem_ordNodes.2 ⟨hxT, hxR, Or.inr ⟨y, hyT, hyR, hyx⟩⟩)

/-- An ordinary-paired node is an event node. -/
theorem inEv_of_mem_ordNodes {R T : Finset Site} {x : Site} (hx : x ∈ ordNodes R T) :
    inEv R T x := by
  obtain ⟨_, _, hc⟩ := mem_ordNodes.1 hx
  rcases hc with ⟨hsT, _⟩ | ⟨y, hyT, _, hyx⟩
  · exact Or.inr (Or.inl (Finset.mem_union_left _ hsT))
  · exact Or.inr (Or.inr ⟨y, Finset.mem_union_left _ hyT, hyx⟩)

theorem ordPairs_le_card_ordNodes (R T : Finset Site) : ordPairs R T ≤ (ordNodes R T).card := by
  unfold ordPairs
  refine Finset.card_le_card fun x hx => ?_
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union] at hx
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  exact mem_ordNodes.2 ⟨hx1.resolve_right hx3, hx3, Or.inl ⟨hx2.resolve_right hx4, hx4⟩⟩

theorem pow_ordPairs_le_prod {b : ℚ} (hb : 0 ≤ b) (R T : Finset Site) :
    (1 + b) ^ ordPairs R T ≤ ∏ _x ∈ ordNodes R T, (1 + b) := by
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (by linarith) (ordPairs_le_card_ordNodes R T)

section GF
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (ω : ℕ → Site → ℚ) (S : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
include hr

theorem GCf_nonneg (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hω0 : ∀ t x, 0 ≤ ω t x) :
    ∀ (n t : ℕ) (T : Finset Site), 0 ≤ GCf q r F roots a b ω n t T := by
  intro n
  induction n with
  | zero =>
    intro t T
    show 0 ≤ (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0)
    split_ifs
    · exact pow_nonneg (by linarith [ha t]) _
    · exact le_rfl
  | succ n ih =>
    intro t T
    show 0 ≤ (1 + a t) ^ (T ∩ roots t).card *
        ((1 + b t) ^ rootPairs (roots t) T *
          ((∏ x ∈ ordNodes (roots t) T, ω t x) *
            ∑ T' ∈ (kids (T ∪ roots t)).powerset,
              if coreOK (roots t) T T' then
                pp q r F t ^ T'.card * GCf q r F roots a b ω n (t + 1) T'
              else 0))
    refine mul_nonneg (pow_nonneg (by linarith [ha t]) _)
      (mul_nonneg (pow_nonneg (by linarith [hb t]) _)
        (mul_nonneg (Finset.prod_nonneg fun x _ => hω0 t x)
          (Finset.sum_nonneg fun T' _ => ?_)))
    split_ifs
    · exact mul_nonneg (pow_nonneg (hr.hpp t) _) (ih (t + 1) T')
    · exact le_rfl

theorem GCf_le (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hω0 : ∀ t x, 0 ≤ ω t x)
    (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ S t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ S t x)
    (hEvO : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * (ω t x * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c)) ≤ S t x)
    (hOrd : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      ω t x * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ S t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c)) - 1 ≤ S t x) :
    ∀ (n t : ℕ) (T : Finset Site),
      GCf q r F roots a b ω n t T ≤ Cg Γ n t * ∏ x ∈ T, S t x := by
  have hCg : ∀ n t, 1 ≤ Cg Γ n t := by
    intro n
    induction n with
    | zero => intro t; simp [Cg]
    | succ n ih =>
      intro t
      show 1 ≤ Γ t * Cg Γ n (t + 1)
      exact one_le_mul_of_one_le_of_one_le (hΓ1 t) (ih (t + 1))
  have hSP : ∀ t (Y : Finset Site), 0 ≤ ∏ x ∈ Y, S t x :=
    fun t Y => Finset.prod_nonneg fun x _ => hS0 t x
  intro n
  induction n with
  | zero =>
    intro t T
    show (if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0) ≤ 1 * ∏ x ∈ T, S t x
    rw [one_mul]
    split_ifs with hT
    · have e : T ∩ roots t = T := Finset.inter_eq_left.mpr hT
      rw [e, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by linarith [ha t])
        (fun x hx => hHit t x (hT hx))
    · exact hSP t T
  | succ n ih =>
    intro t T
    show (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, ω t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  pp q r F t ^ T'.card * GCf q r F roots a b ω n (t + 1) T'
                else 0)) ≤ Cg Γ (n + 1) t * ∏ x ∈ T, S t x
    set R := roots t with hR
    set p := pp q r F t with hp
    have hp0 : 0 ≤ p := hr.hpp t
    set Z := T ∪ R with hZ
    set N := T.filter (fun x => ¬ inEv R T x) with hNdef
    have hNT : N ⊆ T := Finset.filter_subset _ _
    have hNmem : ∀ x, x ∈ N ↔ x ∈ T ∧ ¬ inEv R T x := fun x => Finset.mem_filter
    have hNR : ∀ x ∈ N, x ∉ R := fun x hx hxR =>
      ((hNmem x).mp hx).2 (Or.inl hxR)
    have hNZ : N ⊆ Z := fun x hx => Finset.mem_union_left _ (hNT hx)
    -- the kid factor of a site
    have hfac : ∀ c, 1 ≤ 1 + p * S (t + 1) c := fun c => by
      have := mul_nonneg hp0 (hS0 (t + 1) c)
      linarith
    have hk1 : ∀ x, 1 ≤ ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) :=
      fun x => one_le_prod_sd _ _ fun c _ => hfac c
    -- disjointness of the blocks of the non-event nodes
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
    -- the kids of Z split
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
        (if coreOK R T T' then p ^ T'.card * GCf q r F roots a b ω n (t + 1) T' else 0) ≤
        Cg Γ n (t + 1) *
          ((∏ c ∈ K0, (1 + p * S (t + 1) c)) *
            ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)) := by
      have hcv := sum_cover (fun c => p * S (t + 1) c) (fun x => kids {x}) N K0 hdis1 hNN
      beta_reduce at hcv
      rw [← hKZ] at hcv
      rw [← hcv, Finset.mul_sum]
      refine Finset.sum_le_sum fun T' _ => ?_
      by_cases hc : coreOK R T T'
      · rw [if_pos hc, if_pos ((hcover T').mp hc)]
        have e : ∏ c ∈ T', (p * S (t + 1) c) = p ^ T'.card * ∏ c ∈ T', S (t + 1) c := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        rw [e, ← mul_assoc, mul_comm (Cg Γ n (t + 1)) (p ^ T'.card), mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (t + 1) T') (pow_nonneg hp0 _)
      · rw [if_neg hc, if_neg (fun h => hc ((hcover T').mpr h))]
        simp
    -- step B : products over the non-event sites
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
    have hB : ∏ c ∈ K0, (1 + p * S (t + 1) c) ≤
        Γ t * ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) := by
      calc ∏ c ∈ K0, (1 + p * S (t + 1) c)
          ≤ ∏ x ∈ Z \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) := by
            rw [hK0, kids_eq_biUnion (Z \ N)]
            exact prod_biUnion_le _ _ _ hfac
        _ = (∏ x ∈ R, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
              ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) := by
            rw [hGZ, Finset.prod_union hGdisj]
        _ ≤ Γ t * ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) :=
            mul_le_mul_of_nonneg_right (hGam t)
              (Finset.prod_nonneg fun x _ => by linarith [hk1 x])
    -- step C : rewards
    have hD1 : (1 + a t) ^ (T ∩ R).card ≤ ∏ x ∈ T ∩ R, S t x := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by linarith [ha t])
        (fun x hx => hHit t x (Finset.mem_inter.mp hx).2)
    have hD2 : (1 + b t) ^ rootPairs R T ≤ ∏ y ∈ T \ R, bumpS (b t) R y :=
      rootPairs_le_bump (b t) (hb t) R T (hroot1 t)
    have hNsub : N ⊆ T \ R := fun x hx => Finset.mem_sdiff.mpr ⟨hNT hx, hNR x hx⟩
    have hbump1 : ∀ x ∈ N, bumpS (b t) R x = 1 := by
      intro x hx
      have hxn := (hNmem x).mp hx
      unfold bumpS
      rw [if_neg]
      intro h
      rcases h with h | ⟨y, hy, hyx⟩
      · exact hxn.2 (Or.inr (Or.inl (Finset.mem_union_right _ h)))
      · exact hxn.2 (Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hy, hyx⟩))
    have hbN : ∏ y ∈ N, bumpS (b t) R y = 1 :=
      Finset.prod_eq_one hbump1
    have hbsplit : ∏ y ∈ T \ R, bumpS (b t) R y =
        (∏ y ∈ (T \ R) \ N, bumpS (b t) R y) := by
      rw [← Finset.prod_sdiff hNsub, hbN, mul_one]
    -- the ordinary-node weight, spread over all event nodes
    have hOE : ordNodes R T ⊆ (T \ R) \ N := by
      intro x hx
      obtain ⟨hxT, hxR, _⟩ := mem_ordNodes.1 hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxT, hxR⟩,
        fun hxN => ((hNmem x).mp hxN).2 (inEv_of_mem_ordNodes hx)⟩
    obtain ⟨wO, hwO1, hwO2⟩ : ∃ wO : Site → ℚ,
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
        bumpS (b t) R x * wO x * ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) ≤ S t x := by
      intro x hx
      have h1 := Finset.mem_sdiff.mp hx
      have h2 := Finset.mem_sdiff.mp h1.1
      have hev : inEv R T x := by
        by_contra hne
        exact h1.2 ((hNmem x).mpr ⟨h2.1, hne⟩)
      by_cases hrp : sh x ∈ R ∨ ∃ y ∈ R, sh y = x
      · have hbx : bumpS (b t) R x = 1 + b t := by
          unfold bumpS
          rw [if_pos hrp]
        by_cases hxO : x ∈ ordNodes R T
        · rw [hbx, hwO1 x hxO, mul_assoc]
          exact hEvO t x h2.2 hrp
        · rw [hbx, hwO2 x hxO, mul_one]
          exact hEv t x h2.2 hrp
      · have hbx : bumpS (b t) R x = 1 := by
          unfold bumpS
          rw [if_neg hrp]
        have hxO : x ∈ ordNodes R T := (event_cases h2.1 h2.2 hev).resolve_right hrp
        rw [hbx, one_mul, hwO1 x hxO]
        exact hOrd t x h2.2 hrp
    have hGenN : ∀ x ∈ N, (∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1 ≤ S t x := by
      intro x hx
      have hxn := (hNmem x).mp hx
      refine hGen t x (hNR x hx) ?_
      intro h
      rcases h with h | ⟨y, hy, hyx⟩
      · exact hxn.2 (Or.inr (Or.inl (Finset.mem_union_right _ h)))
      · exact hxn.2 (Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hy, hyx⟩))
    -- assemble
    have hCn : 0 ≤ Cg Γ n (t + 1) := by linarith [hCg n (t + 1)]
    have hΓ0 : 0 ≤ Γ t := by linarith [hΓ1 t]
    have hsplit : ∏ x ∈ T, S t x = (∏ x ∈ T ∩ R, S t x) * ∏ x ∈ T \ R, S t x :=
      (Finset.prod_inter_mul_prod_diff T R (fun x => S t x)).symm
    have hSsplit : ∏ x ∈ T \ R, S t x =
        (∏ x ∈ (T \ R) \ N, S t x) * ∏ x ∈ N, S t x :=
      (Finset.prod_sdiff hNsub (f := fun x => S t x)).symm
    have hkE : 0 ≤ ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c) :=
      Finset.prod_nonneg fun x _ => by linarith [hk1 x]
    have hgN : 0 ≤ ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1) :=
      Finset.prod_nonneg fun x _ => by linarith [hk1 x]
    have hwE : 0 ≤ ∏ x ∈ (T \ R) \ N, wO x := Finset.prod_nonneg fun x _ => hwO0 x
    have hEprod : (∏ y ∈ (T \ R) \ N, bumpS (b t) R y) * (∏ x ∈ (T \ R) \ N, wO x) *
        (∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
        (∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)) ≤
        ∏ x ∈ T \ R, S t x := by
      rw [hSsplit, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine mul_le_mul ?_ ?_ hgN (Finset.prod_nonneg fun x _ => hS0 t x)
      · exact Finset.prod_le_prod (fun x _ => mul_nonneg
          (mul_nonneg (by linarith [one_le_bumpS (hb t) R x]) (hwO0 x))
          (by linarith [hk1 x])) hEvR
      · exact Finset.prod_le_prod (fun x hx => by linarith [hk1 x]) hGenN
    have hC1 : (1 + b t) ^ rootPairs R T *
        ((∏ x ∈ ordNodes R T, ω t x) *
          ∑ T' ∈ (kids Z).powerset,
            (if coreOK R T T' then p ^ T'.card * GCf q r F roots a b ω n (t + 1) T' else 0)) ≤
        Cg Γ n (t + 1) * Γ t * ∏ x ∈ T \ R, S t x := by
      have hs : ∑ T' ∈ (kids Z).powerset,
          (if coreOK R T T' then p ^ T'.card * GCf q r F roots a b ω n (t + 1) T' else 0) ≤
          Cg Γ n (t + 1) * (Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x},
            (1 + p * S (t + 1) c)) *
            ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1))) := by
        refine le_trans hA (mul_le_mul_of_nonneg_left ?_ hCn)
        calc (∏ c ∈ K0, (1 + p * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)
            ≤ (Γ t * ∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1) :=
              mul_le_mul_of_nonneg_right hB hgN
          _ = Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)) := by ring
      have hpow : (1 + b t) ^ rootPairs R T ≤ ∏ y ∈ (T \ R) \ N, bumpS (b t) R y := by
        rw [← hbsplit]; exact hD2
      have hpow0 : 0 ≤ (1 + b t) ^ rootPairs R T := pow_nonneg (by linarith [hb t]) _
      have hRHS0 : 0 ≤ Cg Γ n (t + 1) * (Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x},
            (1 + p * S (t + 1) c)) *
            ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1))) :=
        mul_nonneg hCn (mul_nonneg hΓ0 (mul_nonneg hkE hgN))
      rw [hωE]
      calc (1 + b t) ^ rootPairs R T *
            ((∏ x ∈ (T \ R) \ N, wO x) *
              ∑ T' ∈ (kids Z).powerset,
                (if coreOK R T T' then p ^ T'.card * GCf q r F roots a b ω n (t + 1) T'
                  else 0))
          ≤ (1 + b t) ^ rootPairs R T *
            ((∏ x ∈ (T \ R) \ N, wO x) *
              (Cg Γ n (t + 1) * (Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x},
                (1 + p * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hwE) hpow0
        _ ≤ (∏ y ∈ (T \ R) \ N, bumpS (b t) R y) *
            ((∏ x ∈ (T \ R) \ N, wO x) *
              (Cg Γ n (t + 1) * (Γ t * ((∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x},
                (1 + p * S (t + 1) c)) *
                ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1))))) :=
            mul_le_mul_of_nonneg_right hpow (mul_nonneg hwE hRHS0)
        _ = Cg Γ n (t + 1) * Γ t * ((∏ y ∈ (T \ R) \ N, bumpS (b t) R y) *
              (∏ x ∈ (T \ R) \ N, wO x) *
              (∏ x ∈ (T \ R) \ N, ∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) *
              ∏ x ∈ N, ((∏ c ∈ kids {x}, (1 + p * S (t + 1) c)) - 1)) := by ring
        _ ≤ Cg Γ n (t + 1) * Γ t * ∏ x ∈ T \ R, S t x :=
            mul_le_mul_of_nonneg_left hEprod (mul_nonneg hCn hΓ0)
    calc (1 + a t) ^ (T ∩ R).card *
          ((1 + b t) ^ rootPairs R T *
            ((∏ x ∈ ordNodes R T, ω t x) *
              ∑ T' ∈ (kids Z).powerset,
                (if coreOK R T T' then p ^ T'.card * GCf q r F roots a b ω n (t + 1) T'
                  else 0)))
        ≤ (1 + a t) ^ (T ∩ R).card * (Cg Γ n (t + 1) * Γ t * ∏ x ∈ T \ R, S t x) :=
          mul_le_mul_of_nonneg_left hC1 (pow_nonneg (by linarith [ha t]) _)
      _ ≤ (∏ x ∈ T ∩ R, S t x) * (Cg Γ n (t + 1) * Γ t * ∏ x ∈ T \ R, S t x) :=
          mul_le_mul_of_nonneg_right hD1
            (mul_nonneg (mul_nonneg hCn hΓ0) (Finset.prod_nonneg fun x _ => hS0 t x))
      _ = Cg Γ (n + 1) t * ∏ x ∈ T, S t x := by
          rw [hsplit]
          show _ = Γ t * Cg Γ n (t + 1) * _
          ring

/-- `GC` is at most `GCf` as soon as the node weights pay for the ordinary pairs. -/
theorem GC_le_GCf (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hω0 : ∀ t x, 0 ≤ ω t x)
    (hω : ∀ t (T : Finset Site),
      (1 + b t) ^ ordPairs (roots t) T ≤ ∏ x ∈ ordNodes (roots t) T, ω t x) :
    ∀ (n t : ℕ) (T : Finset Site),
      GC q r F roots a b n t T ≤ GCf q r F roots a b ω n t T := by
  intro n
  induction n with
  | zero => intro t T; exact le_rfl
  | succ n ih =>
    intro t T
    have hpp : pp q r F t = F (t + 1) / (q * r t + F (t + 1)) := rfl
    show (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ pairsOf (T ∪ roots t) *
            ∑ T' ∈ (kids (T ∪ roots t)).powerset,
              if coreOK (roots t) T T' then
                (F (t + 1) / (q * r t + F (t + 1))) ^ T'.card * GC q r F roots a b n (t + 1) T'
              else 0) ≤
        (1 + a t) ^ (T ∩ roots t).card *
          ((1 + b t) ^ rootPairs (roots t) T *
            ((∏ x ∈ ordNodes (roots t) T, ω t x) *
              ∑ T' ∈ (kids (T ∪ roots t)).powerset,
                if coreOK (roots t) T T' then
                  pp q r F t ^ T'.card * GCf q r F roots a b ω n (t + 1) T'
                else 0))
    have hsum : ∑ T' ∈ (kids (T ∪ roots t)).powerset,
          (if coreOK (roots t) T T' then
            (F (t + 1) / (q * r t + F (t + 1))) ^ T'.card * GC q r F roots a b n (t + 1) T'
          else 0) ≤
        ∑ T' ∈ (kids (T ∪ roots t)).powerset,
          (if coreOK (roots t) T T' then
            pp q r F t ^ T'.card * GCf q r F roots a b ω n (t + 1) T'
          else 0) := by
      refine Finset.sum_le_sum fun T' _ => ?_
      by_cases hc : coreOK (roots t) T T'
      · rw [if_pos hc, if_pos hc, hpp]
        exact mul_le_mul_of_nonneg_left (ih (t + 1) T') (pow_nonneg (ppq_nonneg hr t) _)
      · rw [if_neg hc, if_neg hc]
    have hsum0 : 0 ≤ ∑ T' ∈ (kids (T ∪ roots t)).powerset,
          (if coreOK (roots t) T T' then
            pp q r F t ^ T'.card * GCf q r F roots a b ω n (t + 1) T'
          else 0) := by
      refine Finset.sum_nonneg fun T' _ => ?_
      split_ifs
      · exact mul_nonneg (pow_nonneg (hr.hpp t) _) (GCf_nonneg hr roots ω ha hb hω0 n (t + 1) T')
      · exact le_rfl
    have hb1 : 0 ≤ 1 + b t := by linarith [hb t]
    rw [pairsOf_split, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [ha t]) _)
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb1 _)
    exact le_trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg hb1 _))
      (mul_le_mul_of_nonneg_right (hω t T) hsum0)

/-- The ungated bound: `GC` under a product supersolution that pays `ω` on ordinary nodes. -/
theorem GC_le_of_ord (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hω0 : ∀ t x, 0 ≤ ω t x)
    (hω : ∀ t (T : Finset Site),
      (1 + b t) ^ ordPairs (roots t) T ≤ ∏ x ∈ ordNodes (roots t) T, ω t x)
    (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ S t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ S t x)
    (hEvO : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * (ω t x * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c)) ≤ S t x)
    (hOrd : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      ω t x * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ S t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c)) - 1 ≤ S t x)
    (n t : ℕ) (T : Finset Site) :
    GC q r F roots a b n t T ≤ Cg Γ n t * ∏ x ∈ T, S t x :=
  le_trans (GC_le_GCf hr roots ω ha hb hω0 hω n t T)
    (GCf_le hr roots ω S Γ ha hb hω0 hroot1 hS0 hΓ1 hGam hHit hEv hEvO hOrd hGen n t T)

end GF

#print axioms event_cases
#print axioms pow_ordPairs_le_prod
#print axioms GCf_le
#print axioms GC_le_GCf
#print axioms GC_le_of_ord
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
