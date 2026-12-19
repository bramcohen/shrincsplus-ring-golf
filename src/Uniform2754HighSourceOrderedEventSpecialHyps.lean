import Uniform2754HighSourceOrderedEventSpecialTab
/-!
The hypotheses of the labelled assembly, from a checked table (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`special_hyps` : from `TabOK` and the root conventions, the six hypotheses `hS0, hΓ1, hGam, hHit, hEv, hGen` of `GC_le_Cg_add_wo_of_labelled`
(for ALL dates) hold for `Sg = Stab D tab path bit` and `Γ s = GamN s / D^4`.  It is the proof of `special_side_table` with the date guards removed
(beyond date 45 the roots are empty and the table is zero).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The site weight of the table along the chain: the entry of the site's offset from the path, in the orientation of the previous bit. -/
def Stab (D : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (path : ℕ → Site) (bit : ℕ → Bool) (t : ℕ) (x : Site) : ℚ :=
  ((tab t (dl path t x) (bit (t - 1)) : ℕ) : ℚ) / D

section Hyps
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (D : ℕ) (tab : ℕ → ℕ → Bool → ℕ) (aN bN ppN GamN : ℕ → ℕ)
include hr hp

theorem special_hyps (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hr0 : roots 0 = ∅) (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})
    (hr46 : ∀ t, 45 < t → roots t = ∅)
    (hT : TabOK D tab aN bN ppN GamN)
    (haN : ∀ t, t ≤ 45 → a t ≤ (aN t : ℚ) / D)
    (hbN : ∀ t, t ≤ 45 → b t ≤ (bN t : ℚ) / D)
    (hpN : ∀ t, t ≤ 45 → pp q r F t ≤ (ppN t : ℚ) / D) :
    (∀ t x, 0 ≤ Stab D tab path bit t x) ∧
    (∀ t, 1 ≤ (GamN t : ℚ) / (D : ℚ) ^ 4) ∧
    (∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Stab D tab path bit (t + 1) c) ≤
      (GamN t : ℚ) / (D : ℚ) ^ 4) ∧
    (∀ t x, x ∈ roots t → 1 + a t ≤ Stab D tab path bit t x) ∧
    (∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Stab D tab path bit (t + 1) c) ≤
        Stab D tab path bit t x) ∧
    (∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Stab D tab path bit (t + 1) c)) - 1 ≤
        Stab D tab path bit t x) := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hT.hD
  set S : ℕ → Site → ℚ := Stab D tab path bit with hS
  set Γ : ℕ → ℚ := fun s => (GamN s : ℚ) / (D : ℚ) ^ 4 with hΓ
  have hD4 : (0 : ℚ) < (D : ℚ) ^ 4 := by positivity
  have hS0 : ∀ t x, 0 ≤ S t x := fun t x => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hΓ1 : ∀ t, 1 ≤ Γ t := by
    intro t
    rw [hΓ, le_div_iff₀ hD4, one_mul]
    exact_mod_cast hT.hG1 t
  have hroot1 : ∀ t, (roots t).card ≤ 1 := by
    intro t
    cases t with
    | zero => rw [hr0]; simp
    | succ a' =>
      have := Finset.card_le_card (hrs a')
      rwa [Finset.card_singleton] at this
  have hrootmem : ∀ t x, x ∈ roots t → ∃ a', t = a' + 1 ∧ x = rt path bit a' := by
    intro t x hx
    cases t with
    | zero => rw [hr0] at hx; exact absurd hx (Finset.notMem_empty x)
    | succ a' =>
      exact ⟨a', rfl, Finset.mem_singleton.mp (hrs a' hx)⟩
  -- the kid value of a site
  have hkv : ∀ t x (b' : Bool), S (t + 1) (step x b') =
      ((tab (t + 1) ((2 * dl path t x + b'.toNat + 2049 - (bit t).toNat) % 2049) (bit t) : ℕ) : ℚ) / D := by
    intro t x b'
    show ((tab (t + 1) (dl path (t + 1) (step x b')) (bit (t + 1 - 1)) : ℕ) : ℚ) / D = _
    rw [dl_kid path bit hp t x b', Nat.add_sub_cancel]
  have hkid : ∀ t, t ≤ 45 → ∀ x, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤
      (kS D ppN tab t (dl path t x) (bit t) : ℚ) / (D : ℚ) ^ 4 := by
    intro t ht x
    rw [prod_kids_single, hkv t x false, hkv t x true]
    have := kid_prod_le (pp q r F t) (ppN t : ℚ) (D : ℚ) (tab (t + 1) ((2 * dl path t x + (false).toNat + 2049 - (bit t).toNat) % 2049) (bit t) : ℚ) (tab (t + 1) ((2 * dl path t x + (true).toNat + 2049 - (bit t).toNat) % 2049) (bit t) : ℚ) hDq (hr.hpp t) (hpN t ht) (by positivity) (by positivity)
    refine le_trans this (le_of_eq ?_)
    unfold kS kS'
    simp only [Bool.toNat_false, Bool.toNat_true]
    push_cast
    ring_nf
  have hkid1 : ∀ t, 46 ≤ t → ∀ x, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) = 1 := by
    intro t ht x
    rw [prod_kids_single, hkv t x false, hkv t x true, hT.hEnd (t + 1) (by omega),
      hT.hEnd (t + 1) (by omega)]
    simp
  have hk1 : ∀ t x, 1 ≤ ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) := by
    intro t x
    refine one_le_prod_sd _ _ fun c _ => ?_
    have := mul_nonneg (hr.hpp t) (hS0 (t + 1) c)
    linarith
  -- Gamma
  have hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ Γ t := by
    intro t
    by_cases hne : roots t = ∅
    · rw [hne, Finset.prod_empty]; exact hΓ1 t
    · have ht : t < 46 := by
        by_contra hc
        exact hne (hr46 t (by omega))
      obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨a', rfl, rfl⟩ := hrootmem _ _ hx0
      have hsub : roots (a' + 1) ⊆ {rt path bit a'} := hrs a'
      calc ∏ x ∈ roots (a' + 1), ∏ c ∈ kids {x}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c)
          ≤ ∏ x ∈ ({rt path bit a'} : Finset Site),
              ∏ c ∈ kids {x}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c) :=
            prod_le_of_subset_sd _ _ hsub _ (fun x _ => hk1 _ x)
        _ = ∏ c ∈ kids {rt path bit a'}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c) :=
            Finset.prod_singleton _ _
        _ ≤ (kS D ppN tab (a' + 1) (dl path (a' + 1) (rt path bit a')) (bit (a' + 1)) : ℚ) /
              (D : ℚ) ^ 4 := hkid _ (by omega) _
        _ ≤ Γ (a' + 1) := by
            rw [dl_rt path bit hp a', hΓ]
            have hg := hT.hG (a' + 1) (by omega) (by omega) (bit a') (bit (a' + 1))
            exact div_le_div_of_nonneg_right (by exact_mod_cast hg) hD4.le
  have hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x := by
    intro t x hx
    have ht45 : t ≤ 45 := by
      by_contra hc
      have := hr46 t (by omega)
      rw [this] at hx
      exact Finset.notMem_empty _ hx
    obtain ⟨a', rfl, rfl⟩ := hrootmem _ _ hx
    have h1 := hT.hB (a' + 1) (by omega) ht45 (bit a')
    have h2 : S (a' + 1) (rt path bit a') =
        ((tab (a' + 1) (epsv (bit a')) (bit a') : ℕ) : ℚ) / D := by
      show ((tab (a' + 1) (dl path (a' + 1) (rt path bit a')) (bit (a' + 1 - 1)) : ℕ) : ℚ) / D = _
      rw [dl_rt path bit hp a', Nat.add_sub_cancel]
    rw [h2]
    have h3 : (1 : ℚ) + a (a' + 1) ≤ ((D + aN (a' + 1) : ℕ) : ℚ) / D := by
      have := haN (a' + 1) ht45
      push_cast
      rw [add_div, div_self hDq.ne']
      linarith
    refine le_trans h3 (div_le_div_of_nonneg_right ?_ hDq.le)
    exact_mod_cast h1
  have hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c)) - 1 ≤ S t x := by
    intro t x _ _
    by_cases ht : t < 46
    swap
    · rw [hkid1 t (by omega) x]
      linarith [hS0 t x]
    have h1 := hkid t (by omega) x
    have h2 := hT.hA t (by omega) (dl path t x) (dl_lt path t x) (bit (t - 1)) (bit t)
    have h3 : (kS D ppN tab t (dl path t x) (bit t) : ℚ) / (D : ℚ) ^ 4 ≤
        ((tab t (dl path t x) (bit (t - 1)) : ℕ) : ℚ) / D + 1 := by
      rw [div_le_iff₀ hD4]
      have h2' : (kS D ppN tab t (dl path t x) (bit t) : ℚ) ≤
          (D : ℚ) ^ 3 * ((tab t (dl path t x) (bit (t - 1)) : ℕ) + D) := by exact_mod_cast h2
      have : (((tab t (dl path t x) (bit (t - 1)) : ℕ) : ℚ) / D + 1) * (D : ℚ) ^ 4 =
          (D : ℚ) ^ 3 * ((tab t (dl path t x) (bit (t - 1)) : ℕ) + D) := by
        field_simp
      rw [this]
      exact h2'
    show _ ≤ ((tab t (dl path t x) (bit (t - 1)) : ℕ) : ℚ) / D
    linarith
  have hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ S t x := by
    intro t x _ hpart
    have ht : t < 46 := by
      by_contra hc
      have hre := hr46 t (by omega)
      rcases hpart with h | ⟨y, hy, _⟩
      · rw [hre] at h; exact Finset.notMem_empty _ h
      · rw [hre] at hy; exact Finset.notMem_empty _ hy
    have hdl : ∃ a', t = a' + 1 ∧ (dl path t x = (epsv (bit a') + 1025) % 2049 ∨
        dl path t x = (epsv (bit a') + 1024) % 2049) := by
      rcases hpart with h | ⟨y, hy, hyx⟩
      · obtain ⟨a', rfl, e⟩ := hrootmem _ _ h
        refine ⟨a', rfl, Or.inl ?_⟩
        have h1 := dl_sh path (a' + 1) x
        rw [e, dl_rt path bit hp a'] at h1
        have h2 := dl_lt path (a' + 1) x
        have h3 : epsv (bit a') = 1 ∨ epsv (bit a') = 2048 := by cases bit a' <;> simp [epsv]
        omega
      · obtain ⟨a', rfl, e⟩ := hrootmem _ _ hy
        refine ⟨a', rfl, Or.inr ?_⟩
        have h1 := dl_sh path (a' + 1) y
        rw [hyx, e, dl_rt path bit hp a'] at h1
        have h3 : epsv (bit a') = 1 ∨ epsv (bit a') = 2048 := by cases bit a' <;> simp [epsv]
        omega
    obtain ⟨a', rfl, hd⟩ := hdl
    have hC := hT.hC (a' + 1) (by omega) (by omega) (dl path (a' + 1) x) (dl_lt path _ x) (bit a') (bit (a' + 1)) hd
    have h1 := hkid (a' + 1) (by omega) x
    have hbN' := hbN (a' + 1) (by omega)
    have hk0 : 0 ≤ ∏ c ∈ kids {x}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c) := by
      linarith [hk1 (a' + 1) x]
    have hb0 := hb (a' + 1)
    calc (1 + b (a' + 1)) * ∏ c ∈ kids {x}, (1 + pp q r F (a' + 1) * S (a' + 1 + 1) c)
        ≤ (((D + bN (a' + 1) : ℕ) : ℚ) / D) *
            ((kS D ppN tab (a' + 1) (dl path (a' + 1) x) (bit (a' + 1)) : ℚ) / (D : ℚ) ^ 4) := by
          refine mul_le_mul ?_ h1 hk0 (by positivity)
          push_cast
          rw [add_div, div_self hDq.ne']
          linarith
      _ ≤ ((tab (a' + 1) (dl path (a' + 1) x) (bit a') : ℕ) : ℚ) / D := by
          have hC' : ((D + bN (a' + 1) : ℕ) : ℚ) *
              (kS D ppN tab (a' + 1) (dl path (a' + 1) x) (bit (a' + 1)) : ℚ) ≤
              (D : ℚ) ^ 4 * (tab (a' + 1) (dl path (a' + 1) x) (bit a') : ℚ) := by
            exact_mod_cast hC
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hDq]
          nlinarith [hC', hDq]
      _ = S (a' + 1) x := by
          show _ = ((tab (a' + 1) (dl path (a' + 1) x) (bit (a' + 1 - 1)) : ℕ) : ℚ) / D
          rw [Nat.add_sub_cancel]
  exact ⟨hS0, hΓ1, hGam, hHit, hEv, hGen⟩

end Hyps

#print axioms special_hyps
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
