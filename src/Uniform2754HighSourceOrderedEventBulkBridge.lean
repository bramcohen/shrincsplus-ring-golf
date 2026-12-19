import Uniform2754HighSourceOrderedEventFwd
import Uniform2754HighSourceOrderedEventBulk
/-!
The bridge from the abstract bulk lemma to the cover process (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `piw_eq_kmu` : for `A subset K`, `piw w Fp (w + Fp) K A = kmu (Fp / (w + Fp)) K (K \ A)` (the closing weight of `A` is the kid measure of the kept set `K \ A`).
* `Estep_eq_kmu` : `Estep s Y h = sum over Y' subset kids Z of kmu (pp s) (kids Z) Y' * h Y'` with `Z = Y union roots s`.
* `pp_le_one`.
* `Estep_fullW_le` (Lemma B for one step of the process): for `S, Psi >= 0`, `Psi` symmetric, a block label `blk` and an owner relation `own` on the kids of `Z` as in Lemma B,
  `Estep s Y (fullW S Psi) <= prod over blocks B of Qb (S * Aown) Psi blk (pp s) (kids Z) B`.
* `Estep_fullW_le_B1` : all blocks singletons: `<= prod over c in kids Z of (1 - pp s + pp s * S c * Aown c)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem piw_eq_kmu (w Fp : ℚ) (hκ : w + Fp ≠ 0) (K A : Finset Site) (hA : A ⊆ K) :
    piw w Fp (w + Fp) K A = kmu (Fp / (w + Fp)) K (K \ A) := by
  unfold piw kmu
  rw [Finset.sdiff_sdiff_eq_self hA, Finset.card_sdiff_of_subset hA]
  have hak : A.card ≤ K.card := Finset.card_le_card hA
  have hk : (w + Fp) ^ K.card = (w + Fp) ^ A.card * (w + Fp) ^ (K.card - A.card) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : 1 - Fp / (w + Fp) = w / (w + Fp) := by
    field_simp
    ring
  rw [h1, div_pow, div_pow, hk]
  field_simp

theorem Estep_eq_kmu (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) (Y : Finset Site)
    (h : Finset Site → ℚ) (hκ : q * r s + F (s + 1) ≠ 0) :
    Estep q r F roots s Y h =
      ∑ Y' ∈ (kids (Y ∪ roots s)).powerset, kmu (pp q r F s) (kids (Y ∪ roots s)) Y' * h Y' := by
  unfold Estep
  refine Finset.sum_nbij' (fun A => kids (Y ∪ roots s) \ A) (fun Y' => kids (Y ∪ roots s) \ Y')
    ?_ ?_ ?_ ?_ ?_
  · intro A _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro Y' _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro A hA
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA)
  · intro Y' hY'
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hY')
  · intro A hA
    rw [piw_eq_kmu _ _ hκ _ _ (Finset.mem_powerset.mp hA)]
    rfl

theorem pp_le_one {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (t : ℕ) : pp q r F t ≤ 1 := by
  unfold pp
  have hpos : 0 < q * r t + F (t + 1) := lt_of_le_of_ne (hr.hκ0 t) (hr.hκ t).symm
  rw [div_le_one hpos]
  linarith [hr.hw t]

theorem Estep_fullW_le {β : Type} [DecidableEq β] {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    (roots : ℕ → Finset Site) (s : ℕ) (Y : Finset Site) (S : Site → ℚ) (Psi : Site → Site → ℚ)
    (blk : Site → β) (own : Site → Site → Prop) (hS : ∀ c, 0 ≤ S c)
    (hsym : ∀ c c', Psi c c' = Psi c' c) (hPsi : ∀ c c', 0 ≤ Psi c c')
    (hown : ∀ c ∈ kids (Y ∪ roots s), ∀ c' ∈ kids (Y ∪ roots s), blk c ≠ blk c' →
      own c c' ∨ own c' c) :
    Estep q r F roots s Y (fullW S Psi) ≤
      ∏ B ∈ (kids (Y ∪ roots s)).image blk,
        Qb (fun c => S c * Aown Psi blk own (kids (Y ∪ roots s)) c) Psi blk (pp q r F s)
          (kids (Y ∪ roots s)) B := by
  rw [Estep_eq_kmu q r F roots s Y _ (hr.hκ s)]
  exact lemmaB S Psi blk own (pp q r F s) (hr.hpp s) (pp_le_one hr s) (kids (Y ∪ roots s)) hS hsym
    hPsi hown

theorem Estep_fullW_le_B1 {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    (roots : ℕ → Finset Site) (s : ℕ) (Y : Finset Site) (S : Site → ℚ) (Psi : Site → Site → ℚ)
    (own : Site → Site → Prop) (hS : ∀ c, 0 ≤ S c)
    (hsym : ∀ c c', Psi c c' = Psi c' c) (hPsi : ∀ c c', 0 ≤ Psi c c')
    (hown : ∀ c ∈ kids (Y ∪ roots s), ∀ c' ∈ kids (Y ∪ roots s), c ≠ c' →
      own c c' ∨ own c' c) :
    Estep q r F roots s Y (fullW S Psi) ≤
      ∏ c ∈ kids (Y ∪ roots s),
        (1 - pp q r F s + pp q r F s * (S c * Aown Psi (fun x : Site => x) own (kids (Y ∪ roots s)) c)) := by
  rw [Estep_eq_kmu q r F roots s Y _ (hr.hκ s)]
  exact lemmaB1 (pp q r F s) (hr.hpp s) (pp_le_one hr s) (kids (Y ∪ roots s)) S hS Psi hsym hPsi
    own hown

#print axioms Estep_eq_kmu
#print axioms Estep_fullW_le
#print axioms Estep_fullW_le_B1
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
