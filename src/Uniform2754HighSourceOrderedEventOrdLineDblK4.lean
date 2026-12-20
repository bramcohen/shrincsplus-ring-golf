import Uniform2754HighSourceOrderedEventOrdLineTypeK4D
import Uniform2754HighSourceOrderedEventOrdLineBlocksK3
/-!
The certificate product over a heavy stretch with doubled sites (danieljperry-c1).
DRAFT, checked standalone (not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.
Imports OrdLineTypeK4D (`tyK4D`, `scanD`, and through it Amine's OrdDoubledShape: `llKind`, `dblTyK4`, `pairTyK4`,
`dblProdK4`, `pairProdK4` with their numeric bounds) and OrdLineBlocksK3 (`eK_block`, `list_prod_map_range`).

Amine's `dblTyK4 L q i` / `pairTyK4 L q i` give the K4 type at position `i` of a stretch of `L` heavy sites whose single
doubled site is at position `q` / whose doubled pair is at the positions `q`, `q + 2`; `dblProdK4 tb L q`,
`pairProdK4 tb L q` are the products of the table values over the stretch (bounded by `C * kapD^(L-2)` in OrdDoubledShape).  `Pf_dbl`, `Pf_pair`: along a heavy stretch of exact length `L` (quiet on both sides, inside the
line) whose doubled sites are exactly these positions, the certificate product of `tyK4D` equals `dblProdK4` /
`pairProdK4`.  `scanD_none_of`, `scanD_some_of`: the scan inside such a stretch.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The certificate product over a stretch with a doubled site

A stretch of `L` heavy sites at positions `0 .. L - 1` (left to right); the depth of position `i` is `min (L - 1 - i) 12`.
Amine's `dblTyK4 L q` is the type at each position when the single doubled site is at position `q`; `pairTyK4 L q` when
the doubled pair is at the positions `q` and `q + 2`.  `Pf_dbl`, `Pf_pair`: the certificate product of `tyK4D` over such
a stretch is the product `dblProdK4` / `pairProdK4` of the table values, which only depends on `(L, q)`. -/

theorem tyK4_ext {t s : TyK4} (h1 : t.1.val = s.1.val) (h2 : t.2.val = s.2.val) : t = s :=
  Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Inside a heavy stretch, the scan from position `d + 1` finds no doubled site when there is none at the positions
`d + 1 .. d + 8` of the stretch. -/
theorem scanD_none_of (p : Pat) (D : ℕ → Bool) (i L d : ℕ) (hd : d < L)
    (hend : p.hv (i + L) = false) (hno : ∀ d', d < d' → d' ≤ d + 8 → d' < L → D (i + d') = false) :
    scanD p D 8 (i + d + 1) = none := by
  rcases hs : scanD p D 8 (i + d + 1) with _ | k
  · rfl
  · exfalso
    obtain ⟨hk, hall, hDt, _⟩ := (scanD_spec p D 8 (i + d + 1) k).1 hs
    rcases Nat.lt_or_ge (d + 1 + k) L with h | h
    · have := hno (d + 1 + k) (by omega) (by omega) h
      rw [show i + (d + 1 + k) = i + d + 1 + k by omega] at this
      rw [this] at hDt
      exact absurd hDt (by simp)
    · have := hall (L - d - 1) (by omega)
      rw [show i + d + 1 + (L - d - 1) = i + L by omega] at this
      rw [this] at hend
      exact absurd hend (by simp)

/-- Inside a heavy stretch, the scan from position `d + 1` finds the doubled site at position `q` (`d < q ≤ d + 8`)
when there is none strictly between. -/
theorem scanD_some_of (p : Pat) (D : ℕ → Bool) (i L d q : ℕ) (hL : ∀ d, d < L → p.hv (i + d) = true) (hq : q < L)
    (hdq : d < q) (hq8 : q ≤ d + 8) (hDq : D (i + q) = true) (hno : ∀ d', d < d' → d' < q → D (i + d') = false) :
    scanD p D 8 (i + d + 1) = some (q - d - 1) := by
  refine (scanD_spec p D 8 (i + d + 1) (q - d - 1)).2 ⟨by omega, ?_, ?_, ?_⟩
  · intro i' hi'
    rw [show i + d + 1 + i' = i + (d + 1 + i') by omega]
    exact hL _ (by omega)
  · rw [show i + d + 1 + (q - d - 1) = i + q by omega]; exact hDq
  · intro i' hi'
    rw [show i + d + 1 + i' = i + (d + 1 + i') by omega]
    exact hno _ (by omega) (by omega)

/-- The types along a heavy stretch with a single doubled site at position `q`. -/
theorem tyK4D_dbl_eq (p : Pat) (D : ℕ → Bool) (hDhv : ∀ j, D j = true → p.hv j = true)
    (i L q : ℕ) (hiL : i + L ≤ 2048) (hL : ∀ d, d < L → p.hv (i + d) = true) (hend : p.hv (i + L) = false)
    (hstart : i = 0 ∨ p.hv (i - 1) = false) (hq : q < L) (hDq : D (i + q) = true)
    (hD : ∀ d, d < L → d ≠ q → D (i + d) = false) (d : ℕ) (hd : d < L) : tyK4D p D (i + d) = dblTyK4 L q d := by
  have hDL : D (i + L) = false := by
    by_contra hc; have := hDhv _ (by simpa using hc); rw [this] at hend; exact absurd hend (by simp)
  -- no doubled site other than `q` at any position `< L + 1`
  have hD' : ∀ d', d' ≤ L → d' ≠ q → D (i + d') = false := by
    intro d' hd' hne
    rcases Nat.lt_or_ge d' L with h | h
    · exact hD d' h hne
    · have : d' = L := by omega
      subst this; exact hDL
  have hDm : ∀ d', d' < L → D (i + d' - 1) = false ∨ D (i + d' + 1) = false := by
    intro d' hd'
    by_cases hq1 : d' + 1 = q
    · left
      rcases d' with _ | d'
      · rcases hstart with h | h
        · subst h; simp [show (0 : ℕ) + 0 - 1 = 0 by rfl]; by_contra hc
          have := hDhv 0 (by simpa using hc)
          -- position 0 of the stretch is heavy; D 0 = true means d' = 0 = q, but q = 1
          rw [show (0 : ℕ) = 0 + 0 by rfl] at this
          have := hD 0 (by omega) (by omega)
          simp at this; rw [this] at hc; exact hc rfl
        · rw [show i + 0 - 1 = i - 1 by omega]
          by_contra hc; have := hDhv _ (by simpa using hc); rw [this] at h; exact absurd h (by simp)
      · rw [show i + (d' + 1) - 1 = i + d' by omega]
        exact hD d' (by omega) (by omega)
    · right
      rw [show i + d' + 1 = i + (d' + 1) by omega]
      exact hD' (d' + 1) (by omega) hq1
  have hLeft : leftPair p D (i + q) = false := by
    by_contra hc
    obtain ⟨⟨_, h1⟩, h2⟩ := (leftPair_iff p D (i + q)).1 (by simpa using hc)
    rcases Nat.lt_or_ge (q + 2) L with h | h
    · have := hD (q + 2) h (by omega); rw [show i + (q + 2) = i + q + 2 by omega] at this
      rw [this] at h2; exact absurd h2 (by simp)
    · rcases Nat.lt_or_ge (q + 1) L with h' | h'
      · have : q + 2 = L := by omega
        rw [show i + q + 2 = i + L by omega] at h2; rw [h2] at hDL; exact absurd hDL (by simp)
      · have : q + 1 = L := by omega
        rw [show i + q + 1 = i + L by omega] at h1; rw [h1] at hend; exact absurd hend (by simp)
  rw [tyK4D_hv p D (i + d) (by omega) (hL d hd)]
  have heK := eK_block p i L hL hend
  rcases Nat.lt_or_ge q d with hqd | hqd
  · -- right of the doubled site: `K`
    have hDd : D (i + d) = false := hD d hd (by omega)
    have hm : midPair D (i + d) = false := by
      by_contra hc
      obtain ⟨_, h3⟩ := (midPair_iff D (i + d)).1 (by simpa using hc)
      rcases hDm d hd with h | h
      · obtain ⟨⟨_, h2⟩, _⟩ := (midPair_iff D (i + d)).1 (by simpa using hc)
        rw [h] at h2; exact absurd h2 (by simp)
      · rw [h] at h3; exact absurd h3 (by simp)
    have hs := scanD_none_of p D i L d hd hend (fun d' h1 _ h3 => hD d' h3 (by omega))
    obtain ⟨a1, a2⟩ := hvTyD_K_val p D (i + d) hDd hm hs
    refine tyK4_ext ?_ ?_
    · rw [a1]; simp [dblTyK4, hqd]
    · rw [a2, heK d hd]; simp [dblTyK4, hqd]
  · rcases Nat.lt_or_ge d q with hdq | hdq
    · -- left of the doubled site
      have hDd : D (i + d) = false := hD d hd (by omega)
      have hm : midPair D (i + d) = false := by
        by_contra hc
        obtain ⟨⟨_, h2⟩, h3⟩ := (midPair_iff D (i + d)).1 (by simpa using hc)
        rcases hDm d hd with h | h
        · rw [h] at h2; exact absurd h2 (by simp)
        · rw [h] at h3; exact absurd h3 (by simp)
      rcases Nat.lt_or_ge (d + 8) q with h8 | h8
      · -- too far: `K`
        have hs := scanD_none_of p D i L d hd hend (fun d' h1 h2 h3 => hD d' h3 (by omega))
        obtain ⟨a1, a2⟩ := hvTyD_K_val p D (i + d) hDd hm hs
        refine tyK4_ext ?_ ?_
        · rw [a1]; simp [dblTyK4, show ¬ q < d by omega, show d ≠ q by omega, show ¬ q ≤ d + 8 by omega]
        · rw [a2, heK d hd]; simp [dblTyK4, show ¬ q < d by omega, show d ≠ q by omega, show ¬ q ≤ d + 8 by omega]
      · -- within eight: `LS`
        have hs := scanD_some_of p D i L d q hL hq hdq h8 hDq (fun d' h1 h2 => hD d' (by omega) (by omega))
        have hL' : leftPair p D (i + d + 1 + (q - d - 1)) = false := by
          rw [show i + d + 1 + (q - d - 1) = i + q by omega]; exact hLeft
        obtain ⟨a1, a2⟩ := hvTyD_LS_val p D (i + d) (q - d - 1) hDd hm hs hL'
        refine tyK4_ext ?_ ?_
        · rw [a1, show i + d + 1 + (q - d - 1) = i + q by omega, heK q hq]
          simp [dblTyK4, show ¬ q < d by omega, show d ≠ q by omega, h8]
        · rw [a2, show q - d - 1 + 1 = q - d by omega]
          simp [dblTyK4, show ¬ q < d by omega, show d ≠ q by omega, h8] <;> omega
    · -- the doubled site itself: `DS`
      have hdq' : d = q := by omega
      subst hdq'
      obtain ⟨a1, a2⟩ := hvTyD_DS_val p D (i + d) hDq hLeft
      refine tyK4_ext ?_ ?_
      · rw [a1]; simp [dblTyK4]
      · rw [a2, heK d hd]; simp [dblTyK4]

/-- The certificate product over a heavy stretch with a single doubled site at position `q`. -/
theorem Pf_dbl (tb : CertTable TyK4) (p : Pat) (D : ℕ → Bool) (hDhv : ∀ j, D j = true → p.hv j = true)
    (i L q : ℕ) (hiL : i + L ≤ 2048) (hL : ∀ d, d < L → p.hv (i + d) = true)
    (hend : p.hv (i + L) = false) (hstart : i = 0 ∨ p.hv (i - 1) = false) (hq : q < L) (hDq : D (i + q) = true)
    (hD : ∀ d, d < L → d ≠ q → D (i + d) = false) :
    Pf (fun j => tb.f (tyK4D p D j)) L i = dblProdK4 tb L q := by
  rw [Pf_eq_prod]
  unfold dblProdK4
  rw [list_prod_map_range]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [tyK4D_dbl_eq p D hDhv i L q hiL hL hend hstart hq hDq hD d hd]

#print axioms Pf_dbl

/-- The types along a heavy stretch with the doubled pair at the positions `q` and `q + 2`. -/
theorem tyK4D_pair_eq (p : Pat) (D : ℕ → Bool) (hDhv : ∀ j, D j = true → p.hv j = true)
    (i L q : ℕ) (hiL : i + L ≤ 2048) (hL : ∀ d, d < L → p.hv (i + d) = true) (hend : p.hv (i + L) = false)
    (hstart : i = 0 ∨ p.hv (i - 1) = false) (hq : q + 2 < L) (hDq : D (i + q) = true) (hDq2 : D (i + (q + 2)) = true)
    (hD : ∀ d, d < L → d ≠ q → d ≠ q + 2 → D (i + d) = false) (d : ℕ) (hd : d < L) :
    tyK4D p D (i + d) = pairTyK4 L q d := by
  have hDL : D (i + L) = false := by
    by_contra hc; have := hDhv _ (by simpa using hc); rw [this] at hend; exact absurd hend (by simp)
  have hD' : ∀ d', d' ≤ L → d' ≠ q → d' ≠ q + 2 → D (i + d') = false := by
    intro d' hd' hne hne2
    rcases Nat.lt_or_ge d' L with h | h
    · exact hD d' h hne hne2
    · have : d' = L := by omega
      subst this; exact hDL
  have hDq2' : D (i + q + 2) = true := by rw [show i + q + 2 = i + (q + 2) by omega]; exact hDq2
  -- the left site of the pair
  have hLeft : leftPair p D (i + q) = true :=
    (leftPair_iff p D (i + q)).2 ⟨⟨hDq, by rw [show i + q + 1 = i + (q + 1) by omega]; exact hL _ (by omega)⟩, hDq2'⟩
  -- the right site of the pair is not a left site
  have hRight : leftPair p D (i + (q + 2)) = false := by
    by_contra hc
    obtain ⟨⟨_, h1⟩, h2⟩ := (leftPair_iff p D (i + (q + 2))).1 (by simpa using hc)
    rcases Nat.lt_or_ge (q + 4) L with h | h
    · have := hD (q + 4) h (by omega) (by omega); rw [show i + (q + 4) = i + (q + 2) + 2 by omega] at this
      rw [this] at h2; exact absurd h2 (by simp)
    · rcases Nat.lt_or_ge (q + 3) L with h' | h'
      · have : q + 4 = L := by omega
        rw [show i + (q + 2) + 2 = i + L by omega] at h2; rw [h2] at hDL; exact absurd hDL (by simp)
      · have : q + 3 = L := by omega
        rw [show i + (q + 2) + 1 = i + L by omega] at h1; rw [h1] at hend; exact absurd hend (by simp)
  rw [tyK4D_hv p D (i + d) (by omega) (hL d hd)]
  have heK := eK_block p i L hL hend
  have hmid : ∀ d', d' < L → d' ≠ q + 1 → midPair D (i + d') = false := by
    intro d' hd' hne
    by_contra hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := (midPair_iff D (i + d')).1 (by simpa using hc)
    -- `D (i + d' - 1)` and `D (i + d' + 1)`: both are doubled, at distance 2, so they are `q` and `q + 2`
    rcases d' with _ | d'
    · rcases hstart with h | h
      · subst h
        simp at h1
      · rw [show i + 0 - 1 = i - 1 by omega] at h2
        have := hDhv _ h2; rw [this] at h; exact absurd h (by simp)
    · rw [show i + (d' + 1) - 1 = i + d' by omega] at h2
      rw [show i + (d' + 1) + 1 = i + (d' + 2) by omega] at h3
      -- `d'` and `d' + 2` are both doubled positions, so `d' = q`, contradicting `d' + 1 ≠ q + 1`
      by_cases hdq : d' = q
      · exact hne (by omega)
      · by_cases hdq2 : d' = q + 2
        · have := hD' (d' + 2) (by omega) (by omega) (by omega); rw [this] at h3; exact absurd h3 (by simp)
        · have := hD d' (by omega) hdq hdq2; rw [this] at h2; exact absurd h2 (by simp)
  rcases Nat.lt_or_ge (q + 2) d with hqd | hqd
  · -- right of the pair: `K`
    have hDd : D (i + d) = false := hD d hd (by omega) (by omega)
    have hs := scanD_none_of p D i L d hd hend (fun d' h1 _ h3 => hD d' h3 (by omega) (by omega))
    obtain ⟨a1, a2⟩ := hvTyD_K_val p D (i + d) hDd (hmid d hd (by omega)) hs
    refine tyK4_ext ?_ ?_
    · rw [a1]; simp [pairTyK4, hqd]
    · rw [a2, heK d hd]; simp [pairTyK4, hqd]
  · rcases Nat.lt_or_ge d q with hdq | hdq
    · -- left of the pair
      have hDd : D (i + d) = false := hD d hd (by omega) (by omega)
      have hm := hmid d hd (by omega)
      rcases Nat.lt_or_ge (d + 8) q with h8 | h8
      · have hs := scanD_none_of p D i L d hd hend (fun d' h1 h2 h3 => hD d' h3 (by omega) (by omega))
        obtain ⟨a1, a2⟩ := hvTyD_K_val p D (i + d) hDd hm hs
        refine tyK4_ext ?_ ?_
        · rw [a1]
          simp [pairTyK4, show ¬ q + 2 < d by omega, show d ≠ q + 2 by omega, show d ≠ q + 1 by omega, show d ≠ q by omega,
            show ¬ q ≤ d + 8 by omega]
        · rw [a2, heK d hd]
          simp [pairTyK4, show ¬ q + 2 < d by omega, show d ≠ q + 2 by omega, show d ≠ q + 1 by omega, show d ≠ q by omega,
            show ¬ q ≤ d + 8 by omega]
      · have hs := scanD_some_of p D i L d q hL (by omega) hdq h8 hDq (fun d' h1 h2 => hD d' (by omega) (by omega) (by omega))
        have hL' : leftPair p D (i + d + 1 + (q - d - 1)) = true := by
          rw [show i + d + 1 + (q - d - 1) = i + q by omega]; exact hLeft
        obtain ⟨a1, a2⟩ := hvTyD_LL_val p D (i + d) (q - d - 1) hDd hm hs hL'
        refine tyK4_ext ?_ ?_
        · rw [a1, show i + d + 1 + (q - d - 1) + 2 = i + (q + 2) by omega, heK (q + 2) hq]
          simp [pairTyK4, show ¬ q + 2 < d by omega, show d ≠ q + 2 by omega, show d ≠ q + 1 by omega, show d ≠ q by omega, h8]
            <;> first | rfl | (unfold llKind; split_ifs <;> omega)
        · rw [a2, show q - d - 1 + 1 = q - d by omega]
          simp [pairTyK4, show ¬ q + 2 < d by omega, show d ≠ q + 2 by omega, show d ≠ q + 1 by omega, show d ≠ q by omega, h8]
            <;> omega
    · -- the pair itself
      rcases Nat.lt_or_ge d (q + 1) with h1 | h1
      · have hdq' : d = q := by omega
        subst hdq'
        obtain ⟨a1, a2⟩ := hvTyD_DL_val p D (i + d) hLeft
        refine tyK4_ext ?_ ?_
        · rw [a1]; simp [pairTyK4]
        · rw [a2, show i + d + 2 = i + (d + 2) by omega, heK (d + 2) hq]; simp [pairTyK4]
      · rcases Nat.lt_or_ge d (q + 2) with h2 | h2
        · have hdq' : d = q + 1 := by omega
          subst hdq'
          have hDd : D (i + (q + 1)) = false := hD _ hd (by omega) (by omega)
          have hm : midPair D (i + (q + 1)) = true :=
            (midPair_iff D (i + (q + 1))).2 ⟨⟨by omega, by rw [show i + (q + 1) - 1 = i + q by omega]; exact hDq⟩,
              by rw [show i + (q + 1) + 1 = i + (q + 2) by omega]; exact hDq2⟩
          obtain ⟨a1, a2⟩ := hvTyD_MK_val p D (i + (q + 1)) hDd hm
          refine tyK4_ext ?_ ?_
          · rw [a1]; simp [pairTyK4]
          · rw [a2, show i + (q + 1) + 1 = i + (q + 2) by omega, heK (q + 2) hq]; simp [pairTyK4]
        · have hdq' : d = q + 2 := by omega
          subst hdq'
          obtain ⟨a1, a2⟩ := hvTyD_DS_val p D (i + (q + 2)) hDq2 hRight
          refine tyK4_ext ?_ ?_
          · rw [a1]; simp [pairTyK4]
          · rw [a2, heK (q + 2) hq]; simp [pairTyK4]

/-- The certificate product over a heavy stretch with the doubled pair at the positions `q`, `q + 2`. -/
theorem Pf_pair (tb : CertTable TyK4) (p : Pat) (D : ℕ → Bool) (hDhv : ∀ j, D j = true → p.hv j = true)
    (i L q : ℕ) (hiL : i + L ≤ 2048) (hL : ∀ d, d < L → p.hv (i + d) = true)
    (hend : p.hv (i + L) = false) (hstart : i = 0 ∨ p.hv (i - 1) = false) (hq : q + 2 < L) (hDq : D (i + q) = true)
    (hDq2 : D (i + (q + 2)) = true) (hD : ∀ d, d < L → d ≠ q → d ≠ q + 2 → D (i + d) = false) :
    Pf (fun j => tb.f (tyK4D p D j)) L i = pairProdK4 tb L q := by
  rw [Pf_eq_prod]
  unfold pairProdK4
  rw [list_prod_map_range]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [tyK4D_pair_eq p D hDhv i L q hiL hL hend hstart hq hDq hDq2 hD d hd]

#print axioms Pf_pair

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
