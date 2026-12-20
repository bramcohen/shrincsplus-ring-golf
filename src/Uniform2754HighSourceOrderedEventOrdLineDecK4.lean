import Uniform2754HighSourceOrderedEventOrdLineDblK4
/-!
The decomposition of the stage-2 line into maximal heavy stretches with their doubled positions (danieljperry-c1).
DRAFT, checked standalone (not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.
Imports OrdLineDblK4 (`tyK4D`, `dblProdK4`, `pairProdK4`, `Pf_dbl`, `Pf_pair`, and through it OrdLineBlocksK3).

`plainTyK4`, `blockProdK4`: the plain stretch on the K4 table.  `dposIn D L i`: the doubled positions of the stretch
of `L` sites at `i`.  `stretchProdK4 tb L ds`: the stretch product by the list of doubled positions (`[]`: plain,
`[q]`: single, `[q, q']`: the pair at `min q q'`).  `Pf_stretch`: under `DblOk`, the certificate product over a maximal
heavy stretch is `stretchProdK4` of its doubled positions (three doubled sites in a stretch are impossible).
`blocksAuxD` / `blocksInD`: the maximal stretches of a window with their doubled positions; `Pf_tyK4D_le`: the whole
line (quiet cut, first site not heavy, nothing zeroed) is at most `f_B ^ 2047 * f_Bp` times the product over the
stretches of `f_BK * stretchProdK4` (the stage-2 version of `Pf_tyK3_le`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The decomposition of the line into stretches with their doubled positions -/

/-- The type at position `i` of a plain stretch of `L` heavy sites (no doubled site). -/
def plainTyK4 (L i : ℕ) : TyK4 := ((2 : Fin 42), ⟨min (L - 1 - i) 12, by omega⟩)

/-- The certificate product over a plain stretch of `L` kid sites (the K4 version of `blockProdK3`). -/
def blockProdK4 (tb : CertTable TyK4) (L : ℕ) : ℚ := ((List.range L).map (fun i => tb.f (plainTyK4 L i))).prod

/-- The doubled positions of the stretch of `L` sites starting at `i`. -/
def dposIn (D : ℕ → Bool) (L i : ℕ) : List ℕ := (List.range L).filter (fun d => D (i + d))

theorem mem_dposIn (D : ℕ → Bool) (L i d : ℕ) : d ∈ dposIn D L i ↔ d < L ∧ D (i + d) = true := by
  simp [dposIn, List.mem_filter]

theorem dposIn_nodup (D : ℕ → Bool) (L i : ℕ) : (dposIn D L i).Nodup := List.Nodup.filter _ List.nodup_range

/-- The certificate product over a stretch of `L` sites with the given doubled positions. -/
def stretchProdK4 (tb : CertTable TyK4) (L : ℕ) : List ℕ → ℚ
  | [] => blockProdK4 tb L
  | [q] => dblProdK4 tb L q
  | [q, q'] => pairProdK4 tb L (min q q')
  | _ => 0

theorem tyK4D_plain_eq (p : Pat) (D : ℕ → Bool) (hDhv : ∀ j, D j = true → p.hv j = true)
    (i L : ℕ) (hiL : i + L ≤ 2048) (hL : ∀ d, d < L → p.hv (i + d) = true) (hend : p.hv (i + L) = false)
    (hD : ∀ d, d < L → D (i + d) = false) (d : ℕ) (hd : d < L) : tyK4D p D (i + d) = plainTyK4 L d := by
  have hDL : D (i + L) = false := by
    by_contra hc; have := hDhv _ (by simpa using hc); rw [this] at hend; exact absurd hend (by simp)
  have hm : midPair D (i + d) = false := by
    by_contra hc
    obtain ⟨_, h3⟩ := (midPair_iff D (i + d)).1 (by simpa using hc)
    rcases Nat.lt_or_ge (d + 1) L with h | h
    · have := hD (d + 1) h; rw [show i + (d + 1) = i + d + 1 by omega] at this; rw [this] at h3; exact absurd h3 (by simp)
    · have : d + 1 = L := by omega
      rw [show i + d + 1 = i + L by omega] at h3; rw [h3] at hDL; exact absurd hDL (by simp)
  have hs := scanD_none_of p D i L d hd hend (fun d' _ _ h3 => hD d' h3)
  rw [tyK4D_hv p D (i + d) (by omega) (hL d hd)]
  obtain ⟨a1, a2⟩ := hvTyD_K_val p D (i + d) (hD d hd) hm hs
  refine tyK4_ext ?_ ?_
  · rw [a1]; rfl
  · rw [a2, eK_block p i L hL hend d hd]; rfl

theorem Pf_plain (tb : CertTable TyK4) (p : Pat) (D : ℕ → Bool) (hDhv : ∀ j, D j = true → p.hv j = true)
    (i L : ℕ) (hiL : i + L ≤ 2048) (hL : ∀ d, d < L → p.hv (i + d) = true) (hend : p.hv (i + L) = false)
    (hD : ∀ d, d < L → D (i + d) = false) : Pf (fun j => tb.f (tyK4D p D j)) L i = blockProdK4 tb L := by
  rw [Pf_eq_prod]
  unfold blockProdK4
  rw [list_prod_map_range]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [tyK4D_plain_eq p D hDhv i L hiL hL hend hD d hd]

/-- The certificate product over a maximal heavy stretch is the product of the table values determined by the
length and the doubled positions. -/
theorem Pf_stretch (tb : CertTable TyK4) (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) (i L : ℕ) (hiL : i + L ≤ 2048)
    (hL : ∀ d, d < L → p.hv (i + d) = true) (hend : p.hv (i + L) = false) (hstart : i = 0 ∨ p.hv (i - 1) = false) :
    Pf (fun j => tb.f (tyK4D p D j)) L i = stretchProdK4 tb L (dposIn D L i) := by
  have hnd := dposIn_nodup D L i
  have hmem := mem_dposIn D L i
  rcases h : dposIn D L i with _ | ⟨q, _ | ⟨q', _ | ⟨q'', rest⟩⟩⟩
  · -- no doubled site
    rw [h] at hmem
    simp only [stretchProdK4]
    refine Pf_plain tb p D hD.hv i L hiL hL hend fun d hd => ?_
    by_contra hc
    have := (hmem d).2 ⟨hd, by simpa using hc⟩
    simp at this
  · -- a single doubled site
    rw [h] at hmem
    simp only [stretchProdK4]
    have hq := (hmem q).1 (by simp)
    refine Pf_dbl tb p D hD.hv i L q hiL hL hend hstart hq.1 hq.2 fun d hd hne => ?_
    by_contra hc
    have := (hmem d).2 ⟨hd, by simpa using hc⟩
    simp at this
    exact hne this
  · -- the pair
    rw [h] at hmem hnd
    simp only [stretchProdK4]
    have hq := (hmem q).1 (by simp)
    have hq' := (hmem q').1 (by simp)
    have hne : q ≠ q' := by simp [List.nodup_cons] at hnd; exact hnd
    have h2 := hD.two _ _ hq.2 hq'.2
    have hpos : D (i + min q q') = true ∧ D (i + (min q q' + 2)) = true ∧ min q q' + 2 < L := by
      rcases h2 with h2 | h2 | h2
      · omega
      · rw [Nat.min_eq_left (by omega)]
        refine ⟨hq.2, ?_, by omega⟩
        rw [show i + (q + 2) = i + q' by omega]; exact hq'.2
      · rw [Nat.min_eq_right (by omega)]
        refine ⟨hq'.2, ?_, by omega⟩
        rw [show i + (q' + 2) = i + q by omega]; exact hq.2
    refine Pf_pair tb p D hD.hv i L (min q q') hiL hL hend hstart hpos.2.2 hpos.1 hpos.2.1 fun d hd hne1 hne2 => ?_
    by_contra hc
    have := (hmem d).2 ⟨hd, by simpa using hc⟩
    simp at this
    omega
  · -- three doubled sites: impossible
    exfalso
    rw [h] at hmem hnd
    have hq := (hmem q).1 (by simp)
    have hq' := (hmem q').1 (by simp)
    have hq'' := (hmem q'').1 (by simp)
    simp [List.nodup_cons] at hnd
    have h1 := hD.two _ _ hq.2 hq'.2
    have h2 := hD.two _ _ hq.2 hq''.2
    have h3 := hD.two _ _ hq'.2 hq''.2
    omega

theorem blockProdK4_nonneg (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (L : ℕ) : 0 ≤ blockProdK4 tb L := by
  unfold blockProdK4
  apply list_prod_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨d, _, rfl⟩ := hx
  exact le_trans zero_le_one (hf1 _)

theorem dblProdK4_nonneg (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (L q : ℕ) : 0 ≤ dblProdK4 tb L q := by
  unfold dblProdK4
  apply list_prod_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨d, _, rfl⟩ := hx
  exact le_trans zero_le_one (hf1 _)

theorem pairProdK4_nonneg (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (L q : ℕ) : 0 ≤ pairProdK4 tb L q := by
  unfold pairProdK4
  apply list_prod_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨d, _, rfl⟩ := hx
  exact le_trans zero_le_one (hf1 _)

theorem stretchProdK4_nonneg (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (L : ℕ) :
    ∀ ds, 0 ≤ stretchProdK4 tb L ds
  | [] => blockProdK4_nonneg tb hf1 L
  | [q] => dblProdK4_nonneg tb hf1 L q
  | [_, _] => pairProdK4_nonneg tb hf1 L _
  | _ :: _ :: _ :: _ => le_rfl

/-- The maximal heavy stretches of the window `[i, i + m)` with their doubled positions, scanned with fuel `k`. -/
def blocksAuxD (p : Pat) (D : ℕ → Bool) : ℕ → ℕ → ℕ → List (ℕ × List ℕ)
  | 0, _, _ => []
  | k + 1, m, i =>
    if m = 0 then []
    else if p.hv i then (hrCap p m i, dposIn D (hrCap p m i) i) :: blocksAuxD p D k (m - hrCap p m i) (i + hrCap p m i)
    else blocksAuxD p D k (m - 1) (i + 1)

/-- The maximal heavy stretches of the window `[i, i + m)` with their doubled positions. -/
def blocksInD (p : Pat) (D : ℕ → Bool) (m i : ℕ) : List (ℕ × List ℕ) := blocksAuxD p D m m i

/-- The stretch factor: `f_BK` times the stretch product. -/
def stretchFac (tb : CertTable TyK4) (b : ℕ × List ℕ) : ℚ := tb.f ((35 : Fin 42), (0 : Fin 13)) * stretchProdK4 tb b.1 b.2

/-- The product of `f` over a window of the line with doubled sites (the stage-2 version of `Pf_tyK3_le_aux`). -/
theorem Pf_tyK4D_le_aux (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (p : Pat) (D : ℕ → Bool) (hD : DblOk p D)
    (hz : ∀ j, p.zero j = false) :
    ∀ k m i, m ≤ k → i + m ≤ 2047 → p.hv (i + m) = false → (i = 0 ∨ p.hv (i - 1) = false ∨ p.hv i = false) →
      Pf (fun j => tb.f (tyK4D p D j)) m i * (if p.hv i then tb.f ((35 : Fin 42), (0 : Fin 13)) else 1) ≤
        tb.f ((0 : Fin 42), (0 : Fin 13)) ^ m * ((blocksAuxD p D k m i).map (stretchFac tb)).prod := by
  have hB1 : 1 ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) := hf1 _
  have hBK1 : 1 ≤ tb.f ((35 : Fin 42), (0 : Fin 13)) := hf1 _
  have hB0 : 0 ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) := le_trans zero_le_one hB1
  have hBK0 : 0 ≤ tb.f ((35 : Fin 42), (0 : Fin 13)) := le_trans zero_le_one hBK1
  have hprod0 : ∀ l : List (ℕ × List ℕ), 0 ≤ (l.map (stretchFac tb)).prod := by
    intro l
    apply list_prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    exact mul_nonneg hBK0 (stretchProdK4_nonneg tb hf1 _ _)
  intro k
  induction k with
  | zero =>
    intro m i hm _ hend _
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.add_zero] at hend
    simp [Pf, blocksAuxD, hend]
  | succ k ih =>
    intro m i hm hi hend hstart
    cases m with
    | zero =>
      simp only [Nat.add_zero] at hend
      simp [Pf, blocksAuxD, hend]
    | succ m =>
      by_cases hv : p.hv i = true
      · -- a heavy stretch starts at `i`
        obtain ⟨L, hLdef⟩ : ∃ L, hrCap p (m + 1) i = L := ⟨_, rfl⟩
        have hL1 : 0 < L := hLdef ▸ (hrCap_pos_iff p m i).2 hv
        have hLle : L ≤ m + 1 := hLdef ▸ hrCap_le p (m + 1) i
        obtain ⟨hspec1, hspec2⟩ := hrCap_spec p (m + 1) i
        rw [hLdef] at hspec1 hspec2
        have hendL : p.hv (i + L) = false := by
          rcases Nat.lt_or_ge L (m + 1) with h | h
          · exact hspec2 h
          · have : L = m + 1 := le_antisymm hLle h
            rw [this]; exact hend
        have hblk : blocksAuxD p D (k + 1) (m + 1) i =
            (L, dposIn D L i) :: blocksAuxD p D k (m + 1 - L) (i + L) := by
          simp [blocksAuxD, hv, hLdef]
        rw [hblk, List.map_cons, List.prod_cons, if_pos hv]
        have hsplit : Pf (fun j => tb.f (tyK4D p D j)) (m + 1) i =
            stretchProdK4 tb L (dposIn D L i) * Pf (fun j => tb.f (tyK4D p D j)) (m + 1 - L) (i + L) := by
          have hstart' : i = 0 ∨ p.hv (i - 1) = false := by
            rcases hstart with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · rw [h] at hv; exact absurd hv (by simp)
          rw [show m + 1 = L + (m + 1 - L) by omega, Pf_add, Pf_stretch tb p D hD i L (by omega) hspec1 hendL hstart']
          congr 2
          omega
        have hih := ih (m + 1 - L) (i + L) (by omega) (by omega)
          (by rw [show i + L + (m + 1 - L) = i + (m + 1) by omega]; exact hend)
          (Or.inr (Or.inr hendL))
        rw [if_neg (by simp [hendL]), mul_one] at hih
        have hsp0 := stretchProdK4_nonneg tb hf1 L (dposIn D L i)
        simp only [stretchFac]
        calc Pf (fun j => tb.f (tyK4D p D j)) (m + 1) i * tb.f ((35 : Fin 42), (0 : Fin 13))
            = stretchProdK4 tb L (dposIn D L i) * tb.f ((35 : Fin 42), (0 : Fin 13)) *
                Pf (fun j => tb.f (tyK4D p D j)) (m + 1 - L) (i + L) := by
              rw [hsplit]; ring
          _ ≤ stretchProdK4 tb L (dposIn D L i) * tb.f ((35 : Fin 42), (0 : Fin 13)) *
              (tb.f ((0 : Fin 42), (0 : Fin 13)) ^ (m + 1 - L) *
                ((blocksAuxD p D k (m + 1 - L) (i + L)).map (stretchFac tb)).prod) :=
              mul_le_mul_of_nonneg_left hih (mul_nonneg hsp0 hBK0)
          _ ≤ stretchProdK4 tb L (dposIn D L i) * tb.f ((35 : Fin 42), (0 : Fin 13)) *
              (tb.f ((0 : Fin 42), (0 : Fin 13)) ^ (m + 1) *
                ((blocksAuxD p D k (m + 1 - L) (i + L)).map (stretchFac tb)).prod) := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hsp0 hBK0)
              apply mul_le_mul_of_nonneg_right _ (hprod0 _)
              exact pow_le_pow_right₀ hB1 (by omega)
          _ = _ := by ring
      · -- a background site at `i`
        have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = blocksAuxD p D k m (i + 1) := by
          simp [blocksAuxD, hv']
        rw [hblk, if_neg (by simp [hv']), mul_one]
        have hih := ih m (i + 1) (by omega) (by omega) (by rw [show i + 1 + m = i + (m + 1) by omega]; exact hend)
          (Or.inr (Or.inl (by rw [Nat.add_sub_cancel]; exact hv')))
        obtain ⟨a2, a1⟩ := tyK4D_bg_val p D i (by omega) hv'
        have hty : tyK4D p D i = if p.hv (i + 1) then ((35 : Fin 42), (0 : Fin 13)) else ((0 : Fin 42), (0 : Fin 13)) := by
          rcases a1 with ⟨a1, hb⟩ | a1 | ⟨a1, hb⟩
          · rw [if_neg (by simp [hb])]; exact tyK4_ext a1 a2
          · exfalso; have := hz i
            -- the type `Z` needs a zeroed site
            have hzi : p.zero i = true := by
              by_contra hc
              have hc' : p.zero i = false := by simpa using hc
              have hh : ¬ p.hit i = true := by simp [hit_false_of p i hv' hc']
              unfold tyK4D at a1
              rw [if_neg (by omega), if_neg (by omega), if_neg (by simp [hc']), if_neg hh] at a1
              by_cases hv1 : p.hv (i + 1) = true
              · rw [if_pos hv1] at a1; exact absurd a1 (by decide)
              · rw [if_neg hv1, if_neg (by omega)] at a1; exact absurd a1 (by decide)
            rw [hzi] at this; exact absurd this (by simp)
          · rw [if_pos hb]; exact tyK4_ext a1 a2
        rw [Pf, hty, pow_succ]
        by_cases hv1 : p.hv (i + 1) = true
        · rw [if_pos hv1] at hih ⊢
          calc tb.f ((35 : Fin 42), (0 : Fin 13)) * Pf (fun j => tb.f (tyK4D p D j)) m (i + 1)
              = Pf (fun j => tb.f (tyK4D p D j)) m (i + 1) * tb.f ((35 : Fin 42), (0 : Fin 13)) := by ring
            _ ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) ^ m * ((blocksAuxD p D k m (i + 1)).map (stretchFac tb)).prod := hih
            _ ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) ^ m * tb.f ((0 : Fin 42), (0 : Fin 13)) *
                ((blocksAuxD p D k m (i + 1)).map (stretchFac tb)).prod := by
                apply mul_le_mul_of_nonneg_right _ (hprod0 _)
                exact le_mul_of_one_le_right (pow_nonneg hB0 m) hB1
        · have hv1' : p.hv (i + 1) = false := by simpa using hv1
          rw [if_neg (by simp [hv1']), mul_one] at hih
          rw [if_neg (by simp [hv1'])]
          calc tb.f ((0 : Fin 42), (0 : Fin 13)) * Pf (fun j => tb.f (tyK4D p D j)) m (i + 1)
              ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) * (tb.f ((0 : Fin 42), (0 : Fin 13)) ^ m *
                ((blocksAuxD p D k m (i + 1)).map (stretchFac tb)).prod) :=
                mul_le_mul_of_nonneg_left hih hB0
            _ = _ := by ring

/-- The product of `f` over the whole stage-2 line (quiet cut, first site not heavy, nothing zeroed): at most
`f_B ^ 2047 * f_Bp` times, per maximal heavy stretch, `f_BK` times the stretch product. -/
theorem Pf_tyK4D_le (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (p : Pat) (D : ℕ → Bool) (hD : DblOk p D)
    (hz : ∀ j, p.zero j = false) (h0 : p.hv 0 = false) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false) :
    Pf (fun j => tb.f (tyK4D p D j)) 2048 0 ≤
      tb.f ((0 : Fin 42), (0 : Fin 13)) ^ 2047 * tb.f ((38 : Fin 42), (0 : Fin 13)) *
        ((blocksInD p D 2047 0).map (stretchFac tb)).prod := by
  have h47 : tyK4D p D 2047 = ((38 : Fin 42), (0 : Fin 13)) := by
    have hzero : p.zero 2047 = false := hz _
    have hhit : p.hit 2047 = false := hit_false_of p 2047 hq7 hzero
    have hv8 : ¬ p.hv (2047 + 1) = true := by simpa using hq8
    unfold tyK4D
    rw [if_neg (by omega), if_neg (by omega), if_neg (by simp [hzero]), if_neg (by simp [hhit]), if_neg hv8, if_pos rfl]
  have hmain := Pf_tyK4D_le_aux tb hf1 p D hD hz 2047 2047 0 le_rfl (by norm_num) hq7 (Or.inl rfl)
  rw [if_neg (by simp [h0]), mul_one] at hmain
  have h1 : Pf (fun j => tb.f (tyK4D p D j)) 1 (0 + 2047) = tb.f ((38 : Fin 42), (0 : Fin 13)) := by
    simp [Pf, h47]
  rw [show (2048 : ℕ) = 2047 + 1 by norm_num, Pf_add (fun j => tb.f (tyK4D p D j)) 2047 1 0, h1]
  unfold blocksInD
  have hBp0 : 0 ≤ tb.f ((38 : Fin 42), (0 : Fin 13)) := le_trans zero_le_one (hf1 _)
  calc Pf (fun j => tb.f (tyK4D p D j)) 2047 0 * tb.f ((38 : Fin 42), (0 : Fin 13))
      ≤ (tb.f ((0 : Fin 42), (0 : Fin 13)) ^ 2047 * ((blocksAuxD p D 2047 2047 0).map (stretchFac tb)).prod) *
          tb.f ((38 : Fin 42), (0 : Fin 13)) := mul_le_mul_of_nonneg_right hmain hBp0
    _ = _ := by ring

#print axioms Pf_stretch
#print axioms Pf_tyK4D_le

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
