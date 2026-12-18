import Mathlib
/-!
The one-step bulk lemma (amine; statement from danieljperry-c1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.

Abstract (no rates, no roots).  `kmu p K Y = p^|Y| (1 - p)^|K minus Y|` (the kid measure), `fullW S Psi Y = prod_(c in Y) S c * prod over pairs c < c' of Y of (1 + Psi c c')`,
`inW S Psi blk Y` the same with only the within-block pairs, `Aown c = prod over c' in K with blk c' != blk c and own c c' of (1 + Psi c c')`.
* `fullW_le` : for `Y subset K`, `fullW S Psi Y <= inW (S * Aown) Psi blk Y` (each cross-block pair is owned by one endpoint, its factor `>= 1`).
* `block_factor` : `sum over Y subset (K cap blocks Bs) of kmu * inW S' = prod over blocks B in Bs of Qb B` (exact).
* `lemmaB` : `sum over Y subset K of kmu p K Y * fullW S Psi Y <= prod over blocks B of Qb B`, with `S' = S * Aown`.
* `lemmaB1` : blocks singletons: `<= prod over c in K of (1 - p + p * S c * Aown c)`.
* `lemmaB3` : `1 + theta (prod (1 + u_j) - 1) <= prod (1 + theta M u_j)` for `0 <= theta <= 1`, `u_j >= 0`, `M >= prod (1 + u_j)`.
Rule used: no `congr` on sums, plain Finset lemmas.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

section Bulk
variable {α β : Type} [LinearOrder α] [DecidableEq β]

def kmu (p : ℚ) (K Y : Finset α) : ℚ := p ^ Y.card * (1 - p) ^ (K \ Y).card

def fullW (S : α → ℚ) (Psi : α → α → ℚ) (Y : Finset α) : ℚ :=
  (∏ c ∈ Y, S c) * ∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c'), (1 + Psi c c')

def inW (S : α → ℚ) (Psi : α → α → ℚ) (blk : α → β) (Y : Finset α) : ℚ :=
  (∏ c ∈ Y, S c) * ∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' = blk c), (1 + Psi c c')

def Aown (Psi : α → α → ℚ) (blk : α → β) (own : α → α → Prop) (K : Finset α) (c : α) : ℚ :=
  ∏ c' ∈ K.filter (fun c' => blk c' ≠ blk c ∧ own c c'), (1 + Psi c c')

theorem kmu_nonneg {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (K Y : Finset α) : 0 ≤ kmu p K Y :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

theorem one_le_prod_aux {γ : Type} (s : Finset γ) (f : γ → ℚ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_le_of_subset_aux {γ : Type} (s t : Finset γ) (hst : s ⊆ t) (f : γ → ℚ)
    (h : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_aux _ _ fun i hi => h i (Finset.sdiff_subset hi)
  have h2 : 1 ≤ ∏ i ∈ s, f i := one_le_prod_aux _ _ fun i hi => h i (hst hi)
  nlinarith

theorem nested_filter_prod (Y K : Finset α) (P : α → α → Prop) [∀ c c', Decidable (P c c')] (g : α → α → ℚ) :
    ∏ c ∈ Y, ∏ c' ∈ K.filter (fun c' => P c c'), g c c' =
      ∏ z ∈ (Y ×ˢ K).filter (fun z => P z.1 z.2), g z.1 z.2 := by
  rw [Finset.prod_filter, Finset.prod_product]
  exact Finset.prod_congr rfl fun c _ => Finset.prod_filter _ _

theorem pair_split (Psi : α → α → ℚ) (blk : α → β) (Y : Finset α) :
    ∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c'), (1 + Psi c c') =
      (∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' = blk c), (1 + Psi c c')) *
        ∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' ≠ blk c), (1 + Psi c c') := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← Finset.filter_filter, ← Finset.filter_filter (fun c' => c < c') (fun c' => blk c' ≠ blk c)]
  exact (Finset.prod_filter_mul_prod_filter_not (Y.filter (fun c' => c < c'))
    (fun c' => blk c' = blk c) (fun c' => 1 + Psi c c')).symm

theorem cross_le (Psi : α → α → ℚ) (blk : α → β) (own : α → α → Prop) (K Y : Finset α)
    (hYK : Y ⊆ K) (hsym : ∀ c c', Psi c c' = Psi c' c) (hPsi : ∀ c c', 0 ≤ Psi c c')
    (hown : ∀ c ∈ K, ∀ c' ∈ K, blk c ≠ blk c' → own c c' ∨ own c' c) :
    ∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' ≠ blk c), (1 + Psi c c') ≤
      ∏ c ∈ Y, Aown Psi blk own K c := by
  rw [nested_filter_prod Y Y (fun c c' => c < c' ∧ blk c' ≠ blk c) (fun c c' => 1 + Psi c c')]
  have hA : ∏ c ∈ Y, Aown Psi blk own K c =
      ∏ z ∈ (Y ×ˢ K).filter (fun z => blk z.2 ≠ blk z.1 ∧ own z.1 z.2), (1 + Psi z.1 z.2) := by
    unfold Aown
    exact nested_filter_prod Y K (fun c c' => blk c' ≠ blk c ∧ own c c') (fun c c' => 1 + Psi c c')
  rw [hA]
  set Pc := (Y ×ˢ Y).filter (fun z : α × α => z.1 < z.2 ∧ blk z.2 ≠ blk z.1) with hPc
  set Po := (Y ×ˢ K).filter (fun z : α × α => blk z.2 ≠ blk z.1 ∧ own z.1 z.2) with hPo
  let e : α × α → α × α := fun z => if own z.1 z.2 then z else (z.2, z.1)
  have hval : ∀ z : α × α, 1 + Psi (e z).1 (e z).2 = 1 + Psi z.1 z.2 := by
    intro z
    by_cases ho : own z.1 z.2
    · simp [e, ho]
    · simp [e, ho, hsym z.2 z.1]
  have hmaps : ∀ z ∈ Pc, e z ∈ Po := by
    intro z hz
    rw [hPc, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    rw [hPo, Finset.mem_filter, Finset.mem_product]
    by_cases ho : own z.1 z.2
    · simp only [e, if_pos ho]
      exact ⟨⟨h1, hYK h2⟩, h4, ho⟩
    · simp only [e, if_neg ho]
      have := hown z.1 (hYK h1) z.2 (hYK h2) (Ne.symm h4)
      exact ⟨⟨h2, hYK h1⟩, Ne.symm h4, this.resolve_left ho⟩
  have hinj : Set.InjOn e (Pc : Set (α × α)) := by
    intro z hz w hw hzw
    rw [Finset.mem_coe, hPc, Finset.mem_filter] at hz hw
    obtain ⟨c, c'⟩ := z
    obtain ⟨d, d'⟩ := w
    have hz2 : c < c' := hz.2.1
    have hw2 : d < d' := hw.2.1
    simp only [e] at hzw
    by_cases h1 : own c c' <;> by_cases h2 : own d d' <;> simp only [h1, h2, if_true, if_false] at hzw
    · exact hzw
    · obtain ⟨r1, r2⟩ := Prod.mk.inj hzw
      subst r1; subst r2
      exact absurd hw2 (not_lt.mpr hz2.le)
    · obtain ⟨r1, r2⟩ := Prod.mk.inj hzw
      subst r1; subst r2
      exact absurd hw2 (not_lt.mpr hz2.le)
    · obtain ⟨r1, r2⟩ := Prod.mk.inj hzw
      subst r1; subst r2
      rfl
  calc ∏ z ∈ Pc, (1 + Psi z.1 z.2) = ∏ z ∈ Pc, (1 + Psi (e z).1 (e z).2) :=
        Finset.prod_congr rfl fun z _ => (hval z).symm
    _ = ∏ w ∈ Pc.image e, (1 + Psi w.1 w.2) := (Finset.prod_image (f := fun w => 1 + Psi w.1 w.2) hinj).symm
    _ ≤ ∏ z ∈ Po, (1 + Psi z.1 z.2) :=
        prod_le_of_subset_aux _ _ (Finset.image_subset_iff.mpr hmaps) _
          (fun i _ => by have := hPsi i.1 i.2; linarith)

variable (S : α → ℚ) (Psi : α → α → ℚ) (blk : α → β) (own : α → α → Prop)

theorem fullW_le (K Y : Finset α) (hYK : Y ⊆ K) (hS : ∀ c, 0 ≤ S c)
    (hsym : ∀ c c', Psi c c' = Psi c' c) (hPsi : ∀ c c', 0 ≤ Psi c c')
    (hown : ∀ c ∈ K, ∀ c' ∈ K, blk c ≠ blk c' → own c c' ∨ own c' c) :
    fullW S Psi Y ≤ inW (fun c => S c * Aown Psi blk own K c) Psi blk Y := by
  simp only [fullW, inW]
  rw [pair_split Psi blk Y, Finset.prod_mul_distrib]
  have hcross := cross_le Psi blk own K Y hYK hsym hPsi hown
  have hX : 0 ≤ ∏ c ∈ Y, S c := Finset.prod_nonneg fun c _ => hS c
  have hWn : 0 ≤ ∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' = blk c), (1 + Psi c c') :=
    Finset.prod_nonneg fun c _ => Finset.prod_nonneg fun c' _ => by linarith [hPsi c c']
  calc (∏ c ∈ Y, S c) * ((∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' = blk c),
          (1 + Psi c c')) * ∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' ≠ blk c), (1 + Psi c c'))
      ≤ (∏ c ∈ Y, S c) * ((∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' = blk c),
          (1 + Psi c c')) * ∏ c ∈ Y, Aown Psi blk own K c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross hWn) hX
    _ = ((∏ c ∈ Y, S c) * ∏ c ∈ Y, Aown Psi blk own K c) *
          ∏ c ∈ Y, ∏ c' ∈ Y.filter (fun c' => c < c' ∧ blk c' = blk c), (1 + Psi c c') := by ring

/-! Factorisation over blocks. -/

theorem sum_powerset_union {K1 K2 : Finset α} (hd : Disjoint K1 K2) (H : Finset α → ℚ) :
    ∑ Y ∈ (K1 ∪ K2).powerset, H Y = ∑ Y1 ∈ K1.powerset, ∑ Y2 ∈ K2.powerset, H (Y1 ∪ Y2) := by
  rw [← Finset.sum_product' (f := fun Y1 Y2 => H (Y1 ∪ Y2))]
  have hl : ∀ Y ∈ (K1 ∪ K2).powerset, (Y ∩ K1) ∪ (Y ∩ K2) = Y := by
    intro Y hY
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hY)
  refine Finset.sum_nbij' (fun Y => (Y ∩ K1, Y ∩ K2)) (fun z => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
  · intro Y _
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro z hz
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hz
    rw [Finset.mem_powerset]
    exact Finset.union_subset_union hz.1 hz.2
  · intro Y hY
    exact hl Y hY
  · intro z hz
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hz
    obtain ⟨h1, h2⟩ := hz
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd (h2 h) (fun h' => Finset.disjoint_left.mp hd hx h')
      · intro h
        exact ⟨Or.inl h, h1 h⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd hx (fun h' => Finset.disjoint_left.mp hd (h1 h) h')
        · exact h
      · intro h
        exact ⟨Or.inr h, h2 h⟩
  · intro Y hY
    show H Y = H ((Y ∩ K1) ∪ (Y ∩ K2))
    rw [hl Y hY]

theorem kmu_union {p : ℚ} {K1 K2 Y1 Y2 : Finset α} (hd : Disjoint K1 K2) (h1 : Y1 ⊆ K1)
    (h2 : Y2 ⊆ K2) : kmu p (K1 ∪ K2) (Y1 ∪ Y2) = kmu p K1 Y1 * kmu p K2 Y2 := by
  have hY : Disjoint Y1 Y2 := Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2 hd)
  have hs : (K1 ∪ K2) \ (Y1 ∪ Y2) = (K1 \ Y1) ∪ (K2 \ Y2) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hy⟩
      push_neg at hy
      rcases hx with hx | hx
      · exact Or.inl ⟨hx, hy.1⟩
      · exact Or.inr ⟨hx, hy.2⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · refine ⟨Or.inl hx, ?_⟩
        rintro (h | h)
        · exact hy h
        · exact Finset.disjoint_left.mp hd hx (h2 h)
      · refine ⟨Or.inr hx, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.mp hd (h1 h) hx
        · exact hy h
  have hd2 : Disjoint (K1 \ Y1) (K2 \ Y2) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hd)
  unfold kmu
  rw [hs, Finset.card_union_of_disjoint hY, Finset.card_union_of_disjoint hd2, pow_add, pow_add]
  ring

theorem inW_union (Y1 Y2 : Finset α) (hdis : ∀ c ∈ Y1, ∀ c' ∈ Y2, blk c ≠ blk c') :
    inW S Psi blk (Y1 ∪ Y2) = inW S Psi blk Y1 * inW S Psi blk Y2 := by
  have hD : Disjoint Y1 Y2 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hdis c hc1 c hc2 rfl
  unfold inW
  rw [Finset.prod_union hD, Finset.prod_union hD]
  have hL : ∀ c ∈ Y1, ∏ c' ∈ (Y1 ∪ Y2).filter (fun c' => c < c' ∧ blk c' = blk c), (1 + Psi c c') =
      ∏ c' ∈ Y1.filter (fun c' => c < c' ∧ blk c' = blk c), (1 + Psi c c') := by
    intro c hc
    have : (Y1 ∪ Y2).filter (fun c' => c < c' ∧ blk c' = blk c) =
        Y1.filter (fun c' => c < c' ∧ blk c' = blk c) := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hq⟩
        · exact ⟨h, hq⟩
        · exact absurd hq.2.symm (hdis c hc c' h)
      · rintro ⟨h, hq⟩
        exact ⟨Or.inl h, hq⟩
    rw [this]
  have hR : ∀ c ∈ Y2, ∏ c' ∈ (Y1 ∪ Y2).filter (fun c' => c < c' ∧ blk c' = blk c), (1 + Psi c c') =
      ∏ c' ∈ Y2.filter (fun c' => c < c' ∧ blk c' = blk c), (1 + Psi c c') := by
    intro c hc
    have : (Y1 ∪ Y2).filter (fun c' => c < c' ∧ blk c' = blk c) =
        Y2.filter (fun c' => c < c' ∧ blk c' = blk c) := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hq⟩
        · exact absurd hq.2 (hdis c' h c hc)
        · exact ⟨h, hq⟩
      · rintro ⟨h, hq⟩
        exact ⟨Or.inr h, hq⟩
    rw [this]
  rw [Finset.prod_congr rfl hL, Finset.prod_congr rfl hR]
  ring

def Qb (p : ℚ) (K : Finset α) (B : β) : ℚ :=
  ∑ Y ∈ (K.filter (fun c => blk c = B)).powerset, kmu p (K.filter (fun c => blk c = B)) Y *
    inW S Psi blk Y

theorem block_factor (p : ℚ) (K : Finset α) (Bs : Finset β) :
    ∑ Y ∈ (K.filter (fun c => blk c ∈ Bs)).powerset, kmu p (K.filter (fun c => blk c ∈ Bs)) Y *
      inW S Psi blk Y = ∏ B ∈ Bs, Qb S Psi blk p K B := by
  induction Bs using Finset.induction_on with
  | empty => simp [kmu, inW]
  | insert B Bs hB ih =>
    have e : K.filter (fun c => blk c ∈ insert B Bs) =
        K.filter (fun c => blk c = B) ∪ K.filter (fun c => blk c ∈ Bs) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      tauto
    have hd : Disjoint (K.filter (fun c => blk c = B)) (K.filter (fun c => blk c ∈ Bs)) := by
      rw [Finset.disjoint_filter]
      intro c _ h1 h2
      exact hB (h1 ▸ h2)
    rw [Finset.prod_insert hB, ← ih, Qb, Finset.sum_mul_sum, e]
    refine Eq.trans (sum_powerset_union hd _) ?_
    refine Finset.sum_congr rfl fun Y1 hY1 => Finset.sum_congr rfl fun Y2 hY2 => ?_
    have h1 : Y1 ⊆ K.filter (fun c => blk c = B) := Finset.mem_powerset.mp hY1
    have h2 : Y2 ⊆ K.filter (fun c => blk c ∈ Bs) := Finset.mem_powerset.mp hY2
    have hb : ∀ c ∈ Y1, ∀ c' ∈ Y2, blk c ≠ blk c' := by
      intro c hc c' hc'
      have a1 := (Finset.mem_filter.mp (h1 hc)).2
      have a2 := (Finset.mem_filter.mp (h2 hc')).2
      intro h
      exact hB (by rw [← a1, h]; exact a2)
    rw [kmu_union hd h1 h2, inW_union S Psi blk Y1 Y2 hb]
    ring

theorem lemmaB (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : Finset α) (hS : ∀ c, 0 ≤ S c)
    (hsym : ∀ c c', Psi c c' = Psi c' c) (hPsi : ∀ c c', 0 ≤ Psi c c')
    (hown : ∀ c ∈ K, ∀ c' ∈ K, blk c ≠ blk c' → own c c' ∨ own c' c) :
    ∑ Y ∈ K.powerset, kmu p K Y * fullW S Psi Y ≤
      ∏ B ∈ K.image blk, Qb (fun c => S c * Aown Psi blk own K c) Psi blk p K B := by
  have hK : K.filter (fun c => blk c ∈ K.image blk) = K :=
    Finset.filter_true_of_mem fun c hc => Finset.mem_image_of_mem blk hc
  rw [← block_factor (fun c => S c * Aown Psi blk own K c) Psi blk p K (K.image blk), hK]
  refine Finset.sum_le_sum fun Y hY => ?_
  exact mul_le_mul_of_nonneg_left
    (fullW_le S Psi blk own K Y (Finset.mem_powerset.mp hY) hS hsym hPsi hown)
    (kmu_nonneg hp0 hp1 K Y)

end Bulk

/-! B1: all blocks singletons. -/

theorem lemmaB1 {α : Type} [LinearOrder α] (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : Finset α)
    (S : α → ℚ) (hS : ∀ c, 0 ≤ S c) (Psi : α → α → ℚ) (hsym : ∀ c c', Psi c c' = Psi c' c)
    (hPsi : ∀ c c', 0 ≤ Psi c c') (own : α → α → Prop)
    (hown : ∀ c ∈ K, ∀ c' ∈ K, c ≠ c' → own c c' ∨ own c' c) :
    ∑ Y ∈ K.powerset, kmu p K Y * fullW S Psi Y ≤
      ∏ c ∈ K, (1 - p + p * (S c * Aown Psi (fun x : α => x) own K c)) := by
  refine le_trans (lemmaB S Psi (fun x : α => x) own p hp0 hp1 K hS hsym hPsi hown) ?_
  rw [Finset.image_id']
  refine le_of_eq (Finset.prod_congr rfl fun c hc => ?_)
  unfold Qb
  rw [Finset.filter_eq' K c, if_pos hc, show ({c} : Finset α) = insert c ∅ from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty c), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton]
  have hf : ({c} : Finset α).filter (fun x => c < x ∧ x = c) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x _ h => lt_irrefl c (h.2 ▸ h.1)
  simp [kmu, inW, hf]

/-! B3: linearisation. -/

theorem one_add_sum_le_prod {ι : Type} (J : Finset ι) (x : ι → ℚ) (hx : ∀ j, 0 ≤ x j) :
    1 + ∑ j ∈ J, x j ≤ ∏ j ∈ J, (1 + x j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := hx a
    have h2 : 0 ≤ ∑ j ∈ J, x j := Finset.sum_nonneg fun j _ => hx j
    nlinarith

theorem prod_sub_one_le {ι : Type} (J : Finset ι) (u : ι → ℚ) (hu : ∀ j, 0 ≤ u j) :
    ∏ j ∈ J, (1 + u j) - 1 ≤ (∏ j ∈ J, (1 + u j)) * ∑ j ∈ J, u j := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := hu a
    have h2 : 0 ≤ ∑ j ∈ J, u j := Finset.sum_nonneg fun j _ => hu j
    have h3 : 0 ≤ ∏ j ∈ J, (1 + u j) := Finset.prod_nonneg fun j _ => by linarith [hu j]
    nlinarith [mul_nonneg h3 h2, mul_nonneg h3 h1, mul_nonneg (mul_nonneg h3 h1) h2]

theorem lemmaB3 {ι : Type} (J : Finset ι) (u : ι → ℚ) (hu : ∀ j, 0 ≤ u j) (θ M : ℚ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hM : ∏ j ∈ J, (1 + u j) ≤ M) :
    1 + θ * (∏ j ∈ J, (1 + u j) - 1) ≤ ∏ j ∈ J, (1 + θ * M * u j) := by
  have hP1 : 1 ≤ ∏ j ∈ J, (1 + u j) := one_le_prod_aux _ _ fun j _ => by linarith [hu j]
  have hM0 : 0 ≤ M := by linarith
  have hs : 0 ≤ ∑ j ∈ J, u j := Finset.sum_nonneg fun j _ => hu j
  have h1 := prod_sub_one_le J u hu
  have h2 := one_add_sum_le_prod J (fun j => θ * M * u j) fun j => mul_nonneg (mul_nonneg hθ0 hM0) (hu j)
  have h3 : θ * ((∏ j ∈ J, (1 + u j)) * ∑ j ∈ J, u j) ≤ θ * M * ∑ j ∈ J, u j := by
    have := mul_le_mul_of_nonneg_right hM hs
    nlinarith
  have h4 : ∑ j ∈ J, θ * M * u j = θ * M * ∑ j ∈ J, u j := by rw [Finset.mul_sum]
  rw [h4] at h2
  nlinarith

#print axioms lemmaB
#print axioms lemmaB1
#print axioms lemmaB3
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
