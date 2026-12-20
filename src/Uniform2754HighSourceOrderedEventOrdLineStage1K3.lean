import Uniform2754HighSourceOrderedEventOrdLineRatioK3
/-!
Stage 1 of the K3 certificate on a line, assembled (danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket
Mathlib import.  Imports OrdLineRatioK3 (hence OrdLineBlocksK3, OrdLineCertK3, OrdLineTypeK3, OrdCutSmall, OrdFarSite
and Amine's OrdCertTableK3, OrdKBlockProd).

Counting: `hvCnt` (heavy sites of a window), `isoAt`, `isoCnt` (isolated heavy sites: heavy, next site not heavy,
previous site not heavy or first of the window).  `blocksAux_pos` (every stretch has length at least `1`),
`blocksAux_sum` (the stretches cover exactly the heavy sites), `isoCnt_le_cnt1` (every isolated heavy site is a stretch
of length `1`).  `sum_ind_eq_card` : the indicator sum of a set along the line from `c` over `2047` sites is its
cardinality when `c + 2047`, `c + 2048` are outside.  For the stage-1 pattern `linePatOf H c` : `blocksIn_linePatOf_sum`
(sum of the stretches `= card H`), `blocksIn_linePatOf_pos`, `card_le_cnt1_blocksIn_linePatOf` (the isolated members of `H`,
e.g. the root kids with both neighbours outside `H`, are stretches of length `1`).

`stage1_K3s10`, `stage1_K3s16` : for a heavy set `H` of `N + R + rho` chain values (`N` the total run length of the
slice, `R >= 1` its runs, `R <= N`, `rho <= 2` root kids `Rt` isolated in `H`), small (`7 card H < 2049`), with
activities at most `a_K` on `H` and at most `a_B` off `H`, some cut `c` has

  6 * cutB u act c <= 6 ^ R * kappa_s ^ N,

the run part of `Phi_s (S)`.  What remains for the one-date step on such slices is the geometric input (`card H`,
the isolated root kids, the activity bounds from `siteAct`) and the wiring into `sliceStep_K0` (`splitE >= 1`,
`xiW >= 1`, casts).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Counting the heavy and the isolated sites of a window -/

/-- The number of heavy sites of the window `[i, i + m)`. -/
def hvCnt (p : Pat) (m i : ℕ) : ℕ := ∑ d ∈ Finset.range m, if p.hv (i + d) = true then 1 else 0

/-- An isolated heavy site of the window `[i, _)`: heavy, the next site not heavy, and the previous site not heavy or
the first site of the window. -/
def isoAt (p : Pat) (i d : ℕ) : Prop :=
  p.hv (i + d) = true ∧ p.hv (i + d + 1) = false ∧ (d = 0 ∨ p.hv (i + d - 1) = false)

instance (p : Pat) (i d : ℕ) : Decidable (isoAt p i d) := by unfold isoAt; infer_instance

/-- The number of isolated heavy sites of the window `[i, i + m)`. -/
def isoCnt (p : Pat) (m i : ℕ) : ℕ := ∑ d ∈ Finset.range m, if isoAt p i d then 1 else 0

theorem blocksAux_pos (p : Pat) : ∀ k m i, ∀ L ∈ blocksAux p k m i, 1 ≤ L := by
  intro k
  induction k with
  | zero => intro m i L hL; simp [blocksAux] at hL
  | succ k ih =>
    intro m i L hL
    cases m with
    | zero => simp [blocksAux] at hL
    | succ m =>
      by_cases hv : p.hv i = true
      · have hblk : blocksAux p (k + 1) (m + 1) i =
            hrCap p (m + 1) i :: blocksAux p k (m + 1 - hrCap p (m + 1) i) (i + hrCap p (m + 1) i) := by
          simp [blocksAux, hv]
        rw [hblk, List.mem_cons] at hL
        rcases hL with rfl | hL
        · exact (hrCap_pos_iff p m i).2 hv
        · exact ih _ _ L hL
      · have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAux p (k + 1) (m + 1) i = blocksAux p k m (i + 1) := by simp [blocksAux, hv']
        rw [hblk] at hL
        exact ih _ _ L hL

/-- The stretches of a window cover exactly its heavy sites. -/
theorem blocksAux_sum (p : Pat) : ∀ k m i, m ≤ k → (blocksAux p k m i).sum = hvCnt p m i := by
  intro k
  induction k with
  | zero =>
    intro m i hm
    have : m = 0 := by omega
    subst this
    simp [blocksAux, hvCnt]
  | succ k ih =>
    intro m i hm
    cases m with
    | zero => simp [blocksAux, hvCnt]
    | succ m =>
      by_cases hv : p.hv i = true
      · obtain ⟨L, hLdef⟩ : ∃ L, hrCap p (m + 1) i = L := ⟨_, rfl⟩
        have hL1 : 0 < L := hLdef ▸ (hrCap_pos_iff p m i).2 hv
        have hLle : L ≤ m + 1 := hLdef ▸ hrCap_le p (m + 1) i
        obtain ⟨hspec1, _⟩ := hrCap_spec p (m + 1) i
        rw [hLdef] at hspec1
        have hblk : blocksAux p (k + 1) (m + 1) i = L :: blocksAux p k (m + 1 - L) (i + L) := by
          simp [blocksAux, hv, hLdef]
        rw [hblk, List.sum_cons, ih (m + 1 - L) (i + L) (by omega)]
        unfold hvCnt
        have hsplit := Finset.sum_range_add (fun d => if p.hv (i + d) = true then 1 else 0) L (m + 1 - L)
        rw [show L + (m + 1 - L) = m + 1 by omega] at hsplit
        rw [hsplit]
        congr 1
        · have hone : ∀ d ∈ Finset.range L, (if p.hv (i + d) = true then 1 else 0) = 1 := by
            intro d hd
            rw [Finset.mem_range] at hd
            rw [if_pos (hspec1 d hd)]
          rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        · apply Finset.sum_congr rfl
          intro d _
          rw [show i + (L + d) = i + L + d by omega]
      · have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAux p (k + 1) (m + 1) i = blocksAux p k m (i + 1) := by simp [blocksAux, hv']
        rw [hblk, ih m (i + 1) (by omega)]
        unfold hvCnt
        have hsplit := Finset.sum_range_add (fun d => if p.hv (i + d) = true then 1 else 0) 1 m
        rw [show 1 + m = m + 1 by omega] at hsplit
        rw [hsplit, Finset.sum_range_one]
        simp only [Nat.add_zero, hv', Bool.false_eq_true, if_false, zero_add]
        apply Finset.sum_congr rfl
        intro d _
        rw [show i + (1 + d) = i + 1 + d by omega]

/-- Every isolated heavy site of a window is a stretch of length `1`. -/
theorem isoCnt_le_cnt1 (p : Pat) : ∀ k m i, m ≤ k → isoCnt p m i ≤ cnt1 (blocksAux p k m i) := by
  intro k
  induction k with
  | zero =>
    intro m i hm
    have : m = 0 := by omega
    subst this
    simp [blocksAux, isoCnt, cnt1]
  | succ k ih =>
    intro m i hm
    cases m with
    | zero => simp [blocksAux, isoCnt, cnt1]
    | succ m =>
      by_cases hv : p.hv i = true
      · obtain ⟨L, hLdef⟩ : ∃ L, hrCap p (m + 1) i = L := ⟨_, rfl⟩
        have hL1 : 0 < L := hLdef ▸ (hrCap_pos_iff p m i).2 hv
        have hLle : L ≤ m + 1 := hLdef ▸ hrCap_le p (m + 1) i
        obtain ⟨hspec1, _⟩ := hrCap_spec p (m + 1) i
        rw [hLdef] at hspec1
        have hblk : blocksAux p (k + 1) (m + 1) i = L :: blocksAux p k (m + 1 - L) (i + L) := by
          simp [blocksAux, hv, hLdef]
        rw [hblk]
        simp only [cnt1]
        unfold isoCnt
        have hsplit := Finset.sum_range_add (fun d => if isoAt p i d then 1 else 0) L (m + 1 - L)
        rw [show L + (m + 1 - L) = m + 1 by omega] at hsplit
        rw [hsplit]
        apply Nat.add_le_add
        · -- inside a stretch only a stretch of length `1` has an isolated site
          by_cases hL : L = 1
          · subst hL
            rw [Finset.sum_range_one]
            split_ifs <;> omega
          · rw [if_neg hL]
            rw [Finset.sum_eq_zero]
            intro d hd
            rw [Finset.mem_range] at hd
            rw [if_neg]
            rintro ⟨_, hnext, hprev⟩
            rcases Nat.lt_or_ge (d + 1) L with h | h
            · have := hspec1 (d + 1) h
              rw [show i + (d + 1) = i + d + 1 by omega] at this
              rw [this] at hnext
              exact Bool.noConfusion hnext
            · have hdL : d = L - 1 := by omega
              rcases hprev with h0 | hprev
              · omega
              · have := hspec1 (d - 1) (by omega)
                rw [show i + (d - 1) = i + d - 1 by omega] at this
                rw [this] at hprev
                exact Bool.noConfusion hprev
        · refine le_trans (Finset.sum_le_sum ?_) (ih (m + 1 - L) (i + L) (by omega))
          intro d _
          split_ifs with h1 h2
          · exact le_refl 1
          · exfalso
            obtain ⟨ha, hb, hc⟩ := h1
            refine h2 ⟨?_, ?_, ?_⟩
            · rw [show i + L + d = i + (L + d) by omega]; exact ha
            · rw [show i + L + d + 1 = i + (L + d) + 1 by omega]; exact hb
            · rcases Nat.eq_zero_or_pos d with hd0 | hd0
              · left; exact hd0
              · right
                rcases hc with hc | hc
                · omega
                · rw [show i + L + d - 1 = i + (L + d) - 1 by omega]; exact hc
          · exact Nat.zero_le _
          · exact le_refl 0
      · have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAux p (k + 1) (m + 1) i = blocksAux p k m (i + 1) := by simp [blocksAux, hv']
        rw [hblk]
        unfold isoCnt
        have hsplit := Finset.sum_range_add (fun d => if isoAt p i d then 1 else 0) 1 m
        rw [show 1 + m = m + 1 by omega] at hsplit
        rw [hsplit, Finset.sum_range_one]
        have h0 : ¬ isoAt p i 0 := by
          rintro ⟨ha, _, _⟩
          rw [Nat.add_zero, hv'] at ha
          exact Bool.noConfusion ha
        rw [if_neg h0, zero_add]
        refine le_trans (Finset.sum_le_sum ?_) (ih m (i + 1) (by omega))
        intro d _
        split_ifs with h1 h2
        · exact le_refl 1
        · exfalso
          obtain ⟨ha, hb, hc⟩ := h1
          refine h2 ⟨?_, ?_, ?_⟩
          · rw [show i + 1 + d = i + (1 + d) by omega]; exact ha
          · rw [show i + 1 + d + 1 = i + (1 + d) + 1 by omega]; exact hb
          · rcases Nat.eq_zero_or_pos d with hd0 | hd0
            · left; exact hd0
            · right
              rcases hc with hc | hc
              · omega
              · rw [show i + 1 + d - 1 = i + (1 + d) - 1 by omega]; exact hc
        · exact Nat.zero_le _
        · exact le_refl 0

/-! ### The heavy set along the line -/

/-- The indicator sum of a set along the line from `c` over `2047` sites is its cardinality when the two remaining sites
(`c + 2047`, `c + 2048`) are not in the set. -/
theorem sum_ind_eq_card (H : Finset (ZMod 2049)) (c : ZMod 2049) (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H)
    (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H) :
    ∑ d ∈ Finset.range 2047, (if c + (d : ZMod 2049) ∈ H then 1 else 0) = H.card := by
  have h1 : ∑ d ∈ Finset.range 2049, (if c + (d : ZMod 2049) ∈ H then 1 else 0) =
      ∑ d ∈ Finset.range 2047, (if c + (d : ZMod 2049) ∈ H then 1 else 0) := by
    have hsplit := Finset.sum_range_add (fun d => if c + (d : ZMod 2049) ∈ H then 1 else 0) 2047 2
    rw [show (2047 + 2 : ℕ) = 2049 by norm_num] at hsplit
    have hz : ∑ x ∈ Finset.range 2, (if c + ((2047 + x : ℕ) : ZMod 2049) ∈ H then 1 else 0) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.add_zero, Nat.reduceAdd]
      rw [if_neg h7, if_neg h8]
    rw [hsplit, hz, add_zero]
  rw [← h1]
  have h2 : H.card = ∑ v ∈ (Finset.univ : Finset (ZMod 2049)), (if v ∈ H then 1 else 0) := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h2]
  refine Finset.sum_nbij' (fun d : ℕ => c + (d : ZMod 2049)) (fun v => (v - c).val) ?_ ?_ ?_ ?_ ?_
  · intro d _; exact Finset.mem_univ _
  · intro v _; rw [Finset.mem_range]; exact ZMod.val_lt _
  · intro d hd
    rw [Finset.mem_range] at hd
    show (c + (d : ZMod 2049) - c).val = d
    rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  · intro v _
    show c + (((v - c).val : ℕ) : ZMod 2049) = v
    rw [ZMod.natCast_zmod_val]
    ring
  · intro d _; rfl

theorem blocksIn_linePatOf_sum (H : Finset (ZMod 2049)) (c : ZMod 2049) (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H)
    (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H) : (blocksIn (linePatOf H c) 2047 0).sum = H.card := by
  unfold blocksIn
  rw [blocksAux_sum (linePatOf H c) 2047 2047 0 le_rfl]
  unfold hvCnt
  rw [← sum_ind_eq_card H c h7 h8]
  apply Finset.sum_congr rfl
  intro d _
  rw [linePatOf_hv, Nat.zero_add]
  simp

theorem blocksIn_linePatOf_pos (H : Finset (ZMod 2049)) (c : ZMod 2049) : ∀ L ∈ blocksIn (linePatOf H c) 2047 0, 1 ≤ L :=
  blocksAux_pos (linePatOf H c) 2047 2047 0

/-- The isolated members of the heavy set (members with both neighbours outside) are isolated heavy sites of the line,
hence stretches of length `1`. -/
theorem card_le_cnt1_blocksIn_linePatOf (H Rt : Finset (ZMod 2049)) (c : ZMod 2049) (hsub : Rt ⊆ H)
    (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H)
    (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) : Rt.card ≤ cnt1 (blocksIn (linePatOf H c) 2047 0) := by
  unfold blocksIn
  refine le_trans ?_ (isoCnt_le_cnt1 (linePatOf H c) 2047 2047 0 le_rfl)
  rw [← sum_ind_eq_card Rt c (fun h => h7 (hsub h)) (fun h => h8 (hsub h))]
  unfold isoCnt
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_range] at hd
  split_ifs with h1 h2
  · exact le_refl 1
  · exfalso
    obtain ⟨hn, hp⟩ := hiso _ h1
    refine h2 ⟨?_, ?_, ?_⟩
    · rw [linePatOf_hv, Nat.zero_add]
      exact decide_eq_true (hsub h1)
    · rw [linePatOf_hv, Nat.zero_add]
      have e : c + ((d + 1 : ℕ) : ZMod 2049) = c + (d : ZMod 2049) + 1 := by push_cast; ring
      rw [e]
      exact decide_eq_false hn
    · rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · left; exact hd0
      · right
        rw [linePatOf_hv, Nat.zero_add]
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have e : c + (d' : ZMod 2049) = c + ((d' + 1 : ℕ) : ZMod 2049) - 1 := by push_cast; ring
        rw [Nat.add_sub_cancel, e]
        exact decide_eq_false hp
  · exact Nat.zero_le _
  · exact le_refl 0

/-! ### Stage 1 of the one-date step on a line: the two tables -/

/-- Stage 1, s10: a heavy set `H` of `N + R + rho` sites (`N` the total run length, `R >= 1` runs, `R <= N`, `rho <= 2`
root kids `Rt`, isolated in `H`), small (`7 card H < 2049`), activities at most `a_K` on `H` and at most the background
`a_B` off `H`: some cut `c` has `6 cutB <= 6 ^ R * kappa_10 ^ N`. -/
theorem stage1_K3s10 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Rt : Finset (ZMod 2049)) (hsub : Rt ⊆ H)
    (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) (hH : 7 * H.card < 2049) (N R : ℕ) (hcard : H.card ≤ N + R + Rt.card) (hcard2 : Rt.card + 2 ≤ H.card)
    (hR : 1 ≤ R) (hN : R ≤ N) (hrho : Rt.card ≤ 2)
    (hhv : ∀ v ∈ H, act v ≤ 132021973 / 25000000) (hbg : ∀ v, v ∉ H → act v ≤ 4031 / 250000000) :
    ∃ c : ZMod 2049, 6 * cutB (8628 / 100000) act c ≤ 6 ^ R * kapK10 ^ N := by
  obtain ⟨c, h0, h7, h8, hcut⟩ := cutB_le_K3s10 hact H hH hhv hbg
  refine ⟨c, ?_⟩
  have hq7 : (linePatOf H c).hv 2047 = false := by rw [linePatOf_hv]; exact decide_eq_false h7
  have hq8 : (linePatOf H c).hv 2048 = false := by rw [linePatOf_hv]; exact decide_eq_false h8
  have hv0 : (linePatOf H c).hv 0 = false := by rw [linePatOf_hv]; simpa using h0
  have hPf := Pf_tyK3_le certTblK3s10 K3s10_f_one (linePatOf H c) (fun _ => rfl) hv0 hq7 hq8
  have hratio := ratio_K3s10 (blocksIn (linePatOf H c) 2047 0) (blocksIn_linePatOf_pos H c) N R Rt.card
    (by rw [blocksIn_linePatOf_sum H c h7 h8]; exact hcard) (by rw [blocksIn_linePatOf_sum H c h7 h8]; exact hcard2) hR hN hrho (card_le_cnt1_blocksIn_linePatOf H Rt c hsub h7 h8 hiso)
  have hc1 : c - 1 = c + ((2048 : ℕ) : ZMod 2049) := by
    have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    have e : c + ((2048 : ℕ) : ZMod 2049) = c - 1 + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
    rw [e, this, add_zero]
  have hbg' : act (c - 1) ≤ certTblK3s10.act ((0 : Fin 40), (0 : Fin 13)) := by
    rw [K3s10_act_B', hc1]; exact hbg _ h8
  have hfront0 : 0 ≤ 1 + act (c - 1) * certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) * certTblK3s10.f cbK3 := by
    have := K3s10_th_nonneg ((0 : Fin 40), (0 : Fin 13))
    have := K3s10_f_one cbK3
    have := hact (c - 1)
    positivity
  have hfront : 1 + act (c - 1) * certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) * certTblK3s10.f cbK3 ≤
      1 + certTblK3s10.act ((0 : Fin 40), (0 : Fin 13)) * certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) *
        certTblK3s10.f cbK3 := by
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (K3s10_f_one cbK3))
    exact mul_le_mul_of_nonneg_right hbg' (K3s10_th_nonneg _)
  have hPf0 : 0 ≤ Pf (fun j => certTblK3s10.f (tyK3 (linePatOf H c) j)) 2048 0 :=
    le_of_lt (Pf_pos (fun j => K3s10_f_one _) 2048 0)
  have hbound0 : 0 ≤ certTblK3s10.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * certTblK3s10.f ((38 : Fin 40), (0 : Fin 13)) *
      ((blocksIn (linePatOf H c) 2047 0).map
        (fun L => certTblK3s10.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 certTblK3s10 L)).prod := by
    apply mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one (K3s10_f_one _)) _) (le_trans zero_le_one (K3s10_f_one _)))
    apply list_prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨L, _, rfl⟩ := hx
    exact mul_nonneg (le_trans zero_le_one (K3s10_f_one _)) (blockProdK3_nonneg _ K3s10_f_one L)
  calc 6 * cutB (8628 / 100000) act c
      ≤ 6 * (Pf (fun j => certTblK3s10.f (tyK3 (linePatOf H c) j)) 2048 0 *
          (1 + act (c - 1) * certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) * certTblK3s10.f cbK3)) :=
        mul_le_mul_of_nonneg_left hcut (by norm_num)
    _ ≤ 6 * ((certTblK3s10.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * certTblK3s10.f ((38 : Fin 40), (0 : Fin 13)) *
          ((blocksIn (linePatOf H c) 2047 0).map
            (fun L => certTblK3s10.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 certTblK3s10 L)).prod) *
          (1 + certTblK3s10.act ((0 : Fin 40), (0 : Fin 13)) * certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) *
            certTblK3s10.f cbK3)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hPf hfront hfront0 hbound0
    _ = 6 * (certTblK3s10.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * certTblK3s10.f ((38 : Fin 40), (0 : Fin 13)) *
          ((blocksIn (linePatOf H c) 2047 0).map
            (fun L => certTblK3s10.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 certTblK3s10 L)).prod) *
          (1 + certTblK3s10.act ((0 : Fin 40), (0 : Fin 13)) * certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) *
            certTblK3s10.f cbK3) := by ring
    _ ≤ 6 ^ R * kapK10 ^ N := hratio

/-- Stage 1, s16: a heavy set `H` of `N + R + rho` sites (`N` the total run length, `R >= 1` runs, `R <= N`, `rho <= 2`
root kids `Rt`, isolated in `H`), small (`7 card H < 2049`), activities at most `a_K` on `H` and at most the background
`a_B` off `H`: some cut `c` has `6 cutB <= 6 ^ R * kappa_16 ^ N`. -/
theorem stage1_K3s16 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Rt : Finset (ZMod 2049)) (hsub : Rt ⊆ H)
    (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) (hH : 7 * H.card < 2049) (N R : ℕ) (hcard : H.card ≤ N + R + Rt.card) (hcard2 : Rt.card + 2 ≤ H.card)
    (hR : 1 ≤ R) (hN : R ≤ N) (hrho : Rt.card ≤ 2)
    (hhv : ∀ v ∈ H, act v ≤ 22925147 / 5000000) (hbg : ∀ v, v ∉ H → act v ≤ 1 / 5000000) :
    ∃ c : ZMod 2049, 6 * cutB (8628 / 100000) act c ≤ 6 ^ R * kapK16 ^ N := by
  obtain ⟨c, h0, h7, h8, hcut⟩ := cutB_le_K3s16 hact H hH hhv hbg
  refine ⟨c, ?_⟩
  have hq7 : (linePatOf H c).hv 2047 = false := by rw [linePatOf_hv]; exact decide_eq_false h7
  have hq8 : (linePatOf H c).hv 2048 = false := by rw [linePatOf_hv]; exact decide_eq_false h8
  have hv0 : (linePatOf H c).hv 0 = false := by rw [linePatOf_hv]; simpa using h0
  have hPf := Pf_tyK3_le certTblK3s16 K3s16_f_one (linePatOf H c) (fun _ => rfl) hv0 hq7 hq8
  have hratio := ratio_K3s16 (blocksIn (linePatOf H c) 2047 0) (blocksIn_linePatOf_pos H c) N R Rt.card
    (by rw [blocksIn_linePatOf_sum H c h7 h8]; exact hcard) (by rw [blocksIn_linePatOf_sum H c h7 h8]; exact hcard2) hR hN hrho (card_le_cnt1_blocksIn_linePatOf H Rt c hsub h7 h8 hiso)
  have hc1 : c - 1 = c + ((2048 : ℕ) : ZMod 2049) := by
    have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    have e : c + ((2048 : ℕ) : ZMod 2049) = c - 1 + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
    rw [e, this, add_zero]
  have hbg' : act (c - 1) ≤ certTblK3s16.act ((0 : Fin 40), (0 : Fin 13)) := by
    rw [K3s16_act_B', hc1]; exact hbg _ h8
  have hfront0 : 0 ≤ 1 + act (c - 1) * certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) * certTblK3s16.f cbK3 := by
    have := K3s16_th_nonneg ((0 : Fin 40), (0 : Fin 13))
    have := K3s16_f_one cbK3
    have := hact (c - 1)
    positivity
  have hfront : 1 + act (c - 1) * certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) * certTblK3s16.f cbK3 ≤
      1 + certTblK3s16.act ((0 : Fin 40), (0 : Fin 13)) * certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) *
        certTblK3s16.f cbK3 := by
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (K3s16_f_one cbK3))
    exact mul_le_mul_of_nonneg_right hbg' (K3s16_th_nonneg _)
  have hPf0 : 0 ≤ Pf (fun j => certTblK3s16.f (tyK3 (linePatOf H c) j)) 2048 0 :=
    le_of_lt (Pf_pos (fun j => K3s16_f_one _) 2048 0)
  have hbound0 : 0 ≤ certTblK3s16.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * certTblK3s16.f ((38 : Fin 40), (0 : Fin 13)) *
      ((blocksIn (linePatOf H c) 2047 0).map
        (fun L => certTblK3s16.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 certTblK3s16 L)).prod := by
    apply mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one (K3s16_f_one _)) _) (le_trans zero_le_one (K3s16_f_one _)))
    apply list_prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨L, _, rfl⟩ := hx
    exact mul_nonneg (le_trans zero_le_one (K3s16_f_one _)) (blockProdK3_nonneg _ K3s16_f_one L)
  calc 6 * cutB (8628 / 100000) act c
      ≤ 6 * (Pf (fun j => certTblK3s16.f (tyK3 (linePatOf H c) j)) 2048 0 *
          (1 + act (c - 1) * certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) * certTblK3s16.f cbK3)) :=
        mul_le_mul_of_nonneg_left hcut (by norm_num)
    _ ≤ 6 * ((certTblK3s16.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * certTblK3s16.f ((38 : Fin 40), (0 : Fin 13)) *
          ((blocksIn (linePatOf H c) 2047 0).map
            (fun L => certTblK3s16.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 certTblK3s16 L)).prod) *
          (1 + certTblK3s16.act ((0 : Fin 40), (0 : Fin 13)) * certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) *
            certTblK3s16.f cbK3)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hPf hfront hfront0 hbound0
    _ = 6 * (certTblK3s16.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * certTblK3s16.f ((38 : Fin 40), (0 : Fin 13)) *
          ((blocksIn (linePatOf H c) 2047 0).map
            (fun L => certTblK3s16.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 certTblK3s16 L)).prod) *
          (1 + certTblK3s16.act ((0 : Fin 40), (0 : Fin 13)) * certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) *
            certTblK3s16.f cbK3) := by ring
    _ ≤ 6 ^ R * kapK16 ^ N := hratio

#print axioms blocksAux_pos
#print axioms blocksAux_sum
#print axioms isoCnt_le_cnt1
#print axioms sum_ind_eq_card
#print axioms blocksIn_linePatOf_sum
#print axioms card_le_cnt1_blocksIn_linePatOf
#print axioms stage1_K3s10
#print axioms stage1_K3s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
