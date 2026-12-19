import Uniform2754HighSourceOrderedEventMarg
/-!
Merge count and the two-coin identity (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `sh x = x + 1024` (mod 2049).  `step x false = step x' true` iff `x' = sh x` (a child is shared only by the partners `x` and `sh x`), `step` is injective in `x` for each `b` (`step_inj`).
* `mrg_le_pairs` : `mrg Z <= |{x in Z : sh x in Z}|` (the merges of a set are bounded by its partner pairs).
* `piw_mem2` : for two distinct sites `c != c'`, `sum over A of piw A * [c in K \ A] * [c' in K \ A] = p^2 * [c in K] * [c' in K]` (two independent coins).
Rule used: no `congr` on sums over `Site`; `Finset.sum_congr` and `congrArg₂` only.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The partner of a site: `x + 1024` modulo 2049. -/
def sh (x : Site) : Site := ⟨(x.val + 1024) % 2049, Nat.mod_lt _ (by norm_num)⟩

theorem step_inj_nat (a a' e : ℕ) (ha : a < 2049) (ha' : a' < 2049)
    (h1 : (2 * a + e) % 2049 = (2 * a' + e) % 2049) : a = a' := by
  have h2 : 2 * a ≡ 2 * a' [MOD 2049] := Nat.ModEq.add_right_cancel' e h1
  have h3 : a ≡ a' [MOD 2049] := Nat.ModEq.cancel_left_of_coprime (by norm_num) h2
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h3

theorem step_inj (b : Bool) {x x' : Site} (h : step x b = step x' b) : x = x' :=
  Fin.ext (step_inj_nat _ _ _ x.isLt x'.isLt (congrArg Fin.val h))

theorem step_partner_nat (a a' : ℕ) (ha' : a' < 2049)
    (h1 : (2 * a + 0) % 2049 = (2 * a' + 1) % 2049) : a' = (a + 1024) % 2049 := by
  have e1 : 2 * (a + 1024) + 1 = 2 * a + 2049 := by ring
  have h2 : 2 * a' + 1 ≡ 2 * (a + 1024) + 1 [MOD 2049] := by
    unfold Nat.ModEq
    rw [e1, Nat.add_mod_right, ← h1, Nat.add_zero]
  have h3 : a' ≡ a + 1024 [MOD 2049] :=
    Nat.ModEq.cancel_left_of_coprime (by norm_num) (Nat.ModEq.add_right_cancel' 1 h2)
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt ha'] at h3

theorem step_partner {x x' : Site} (h : step x false = step x' true) : x' = sh x :=
  Fin.ext (step_partner_nat _ _ x'.isLt (congrArg Fin.val h))

theorem mrg_le_pairs (Z : Finset Site) : mrg Z ≤ (Z.filter (fun x => sh x ∈ Z)).card := by
  set A : Finset Site := Z.image (fun x => step x false) with hA
  set B : Finset Site := Z.image (fun x => step x true) with hB
  have hk : kids Z = A ∪ B := by
    ext c
    rw [mem_kids, Finset.mem_union]
    constructor
    · rintro ⟨x, hx, b, rfl⟩
      cases b
      · exact Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · rintro (h | h)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact ⟨x, hx, false, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact ⟨x, hx, true, rfl⟩
  have hAc : A.card = Z.card :=
    Finset.card_image_of_injOn fun x _ y _ h => step_inj false h
  have hBc : B.card = Z.card :=
    Finset.card_image_of_injOn fun x _ y _ h => step_inj true h
  have hsub : A ∩ B ⊆ (Z.filter (fun x => sh x ∈ Z)).image (fun x => step x false) := by
    intro c hc
    obtain ⟨hcA, hcB⟩ := Finset.mem_inter.mp hc
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hcA
    obtain ⟨x', hx', hxc'⟩ := Finset.mem_image.mp hcB
    have hp : x' = sh x := step_partner (hxc.trans hxc'.symm)
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, hxc⟩
    rw [← hp]
    exact hx'
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∩ B).card ≤ (Z.filter (fun x => sh x ∈ Z)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have h3 : mrg Z = (A ∩ B).card := by
    show 2 * Z.card - (kids Z).card = _
    rw [hk]
    omega
  rw [h3]
  exact h2

theorem piw_mem2 (w Fp : ℚ) (K : Finset Site) (c c' : Site) (hne : c ≠ c') (hκ : w + Fp ≠ 0) :
    ∑ A ∈ K.powerset, piw w Fp (w + Fp) K A * (if c ∈ K \ A then 1 else 0) *
        (if c' ∈ K \ A then 1 else 0) =
      if c ∈ K ∧ c' ∈ K then (Fp / (w + Fp)) ^ 2 else 0 := by
  by_cases hc : c ∈ K ∧ c' ∈ K
  · rw [if_pos hc]
    obtain ⟨hc1, hc2⟩ := hc
    have e1 : ∀ A ∈ K.powerset, piw w Fp (w + Fp) K A * (if c ∈ K \ A then (1 : ℚ) else 0) *
        (if c' ∈ K \ A then (1 : ℚ) else 0) =
        if c ∉ A ∧ c' ∉ A then piw w Fp (w + Fp) K A else 0 := by
      intro A _
      by_cases h1 : c ∈ A
      · simp [h1]
      · by_cases h2 : c' ∈ A
        · simp [h2]
        · simp [h1, h2, hc1, hc2]
    rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
    have hc2' : c' ∈ K.erase c := Finset.mem_erase.mpr ⟨hne.symm, hc2⟩
    have hfil : K.powerset.filter (fun A => c ∉ A ∧ c' ∉ A) = ((K.erase c).erase c').powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨h1, h2, h3⟩ x hx
        exact Finset.mem_erase.mpr ⟨fun e => h3 (e ▸ hx),
          Finset.mem_erase.mpr ⟨fun e => h2 (e ▸ hx), h1 hx⟩⟩
      · intro h
        refine ⟨fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (h hx)), ?_, ?_⟩
        · intro hcA
          have := Finset.mem_of_mem_erase (h hcA)
          simp at this
        · intro hcA
          have := h hcA
          simp at this
    rw [hfil]
    have hK : K.card = ((K.erase c).erase c').card + 2 := by
      have h1 := Finset.card_erase_add_one hc1
      have h2 := Finset.card_erase_add_one hc2'
      omega
    have e2 : ∀ A ∈ ((K.erase c).erase c').powerset, piw w Fp (w + Fp) K A =
        Fp ^ 2 * (w ^ A.card * Fp ^ (((K.erase c).erase c').card - A.card)) /
          (w + Fp) ^ (((K.erase c).erase c').card + 2) := by
      intro A hA
      have hs := Finset.card_le_card (Finset.mem_powerset.mp hA)
      unfold piw
      rw [hK]
      have : ((K.erase c).erase c').card + 2 - A.card =
          (((K.erase c).erase c').card - A.card) + 2 := by omega
      rw [this, pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl e2, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_pow_mul_eq_add_pow, pow_add]
    field_simp
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases h1 : c ∈ K
    · have h2 : c' ∉ K := fun h => hc ⟨h1, h⟩
      have : c' ∉ K \ A := fun h => h2 (Finset.mem_sdiff.mp h).1
      simp [this]
    · have : c ∉ K \ A := fun h => h1 (Finset.mem_sdiff.mp h).1
      simp [this]

#print axioms mrg_le_pairs
#print axioms piw_mem2
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
