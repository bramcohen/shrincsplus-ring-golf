import Uniform2754HighSourceOrderedEventOrdLineCertK4
import Uniform2754HighSourceOrderedEventOrdLineRatioK4
import Uniform2754HighSourceOrderedEventOrdLineStage1K3
/-!
Stage 2 of the one-date step on a line, form (b) accounting (danieljperry-c1).
DRAFT, checked standalone against the real K4 tables with Amine's OrdDoubledShape / OrdForcedLine statements assumed
(not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.
Imports OrdLineCertK4 (`cutB_le_K4Ds10/16`, `forcedB_le_K4Ds10/16`, `linePatZ`, `lineDbl`), OrdLineRatioK4
(`ratio_K4s10/16`, `cnt1D`) and OrdLineStage1K3 (`hvCnt`, `sum_ind_eq_card`).

`Pf_tyK4D_le'`: the product of `f` over a stage-2 line with zeroed sites allowed (`f_Z <= 1`) and any first site (the
forced lines): at most `f_B ^ 2047 * f_Bp` times the stretch factors.  `isoAtD` / `isoCntD` / `isoCntD_le_cnt1D` /
`card_le_cnt1D_blocksInD`: the isolated non-doubled root kids are plain singleton stretches.  `blocksInD_linePatZ_sum`:
the stretch lengths sum to `card H`.  `Pf_line_s10/16`: the product of `f` over any quiet-cut line from `H`, `Dset`, `cs`
is at most `9 / 10 * 6 ^ R * kappa ^ N`.  `stage2_K4s10/16`: with the four window sites `c_k` and their predecessors
`c_k - 1` off `H`, some cut `c` has `cutB <= 91 / 100 * 6 ^ R * kappa ^ N` and
`cutB + 5 * (forced_1 + .. + forced_4) <= 91 / 100 * 6 ^ R * kappa ^ N` (the rational value of `formB` at `Xi = 6`).
The forced terms are `bg * th_max * f_CB * 9 / 10 * 6 ^ R * kappa ^ N` each (`th_max = 11.6` over the table), so the
margin is `0.9 * (1 + 21 * bg * th_max * f_CB) <= 0.91`.

NOT COVERED (left as the hypotheses `hm1 .. hm4`): rows where `c_k - 1` is heavy (Amine: `c_1 - 1` on about two rows per
shape); they need the `Kp` kinds along the forced line `k = 1`.  Also not covered: root kids adjacent to a heavy site
(`hiso`), as in stage 1.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The product of `f` over a stage-2 line with zeroed sites and any first site -/

theorem Pf_tyK4D_nonneg (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (p : Pat) (D : ℕ → Bool) :
    ∀ m i, 0 ≤ Pf (fun j => tb.f (tyK4D p D j)) m i
  | 0, _ => by simp [Pf]
  | m + 1, i => by
    rw [Pf]
    exact mul_nonneg (le_trans zero_le_one (hf1 _)) (Pf_tyK4D_nonneg tb hf1 p D m (i + 1))

/-- The product of `f` over a window of the line with doubled sites, zeroed sites allowed (`f_Z <= 1`); the first site
of the window may be heavy (then the stretch's `f_BK` is on the left). -/
theorem Pf_tyK4D_le_aux' (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (hZ1 : tb.f ((1 : Fin 42), (0 : Fin 13)) ≤ 1)
    (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) :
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
      · -- a background or zeroed site at `i`
        have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = blocksAuxD p D k m (i + 1) := by
          simp [blocksAuxD, hv']
        rw [hblk, if_neg (by simp [hv']), mul_one]
        have hih := ih m (i + 1) (by omega) (by omega) (by rw [show i + 1 + m = i + (m + 1) by omega]; exact hend)
          (Or.inr (Or.inl (by rw [Nat.add_sub_cancel]; exact hv')))
        obtain ⟨a2, a1⟩ := tyK4D_bg_val p D i (by omega) hv'
        have hfty : tb.f (tyK4D p D i) ≤
            if p.hv (i + 1) = true then tb.f ((35 : Fin 42), (0 : Fin 13)) else tb.f ((0 : Fin 42), (0 : Fin 13)) := by
          rcases a1 with ⟨a1, hb⟩ | a1 | ⟨a1, hb⟩
          · rw [if_neg (by simp [hb]), tyK4_ext (s := ((0 : Fin 42), (0 : Fin 13))) a1 a2]
          · rw [tyK4_ext (s := ((1 : Fin 42), (0 : Fin 13))) a1 a2]
            split_ifs
            · exact le_trans hZ1 hBK1
            · exact le_trans hZ1 hB1
          · rw [if_pos hb, tyK4_ext (s := ((35 : Fin 42), (0 : Fin 13))) a1 a2]
        have hP0 := Pf_tyK4D_nonneg tb hf1 p D m (i + 1)
        rw [Pf, pow_succ]
        by_cases hv1 : p.hv (i + 1) = true
        · rw [if_pos hv1] at hih hfty
          calc tb.f (tyK4D p D i) * Pf (fun j => tb.f (tyK4D p D j)) m (i + 1)
              ≤ tb.f ((35 : Fin 42), (0 : Fin 13)) * Pf (fun j => tb.f (tyK4D p D j)) m (i + 1) :=
                mul_le_mul_of_nonneg_right hfty hP0
            _ = Pf (fun j => tb.f (tyK4D p D j)) m (i + 1) * tb.f ((35 : Fin 42), (0 : Fin 13)) := by ring
            _ ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) ^ m * ((blocksAuxD p D k m (i + 1)).map (stretchFac tb)).prod := hih
            _ ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) ^ m * tb.f ((0 : Fin 42), (0 : Fin 13)) *
                ((blocksAuxD p D k m (i + 1)).map (stretchFac tb)).prod := by
                apply mul_le_mul_of_nonneg_right _ (hprod0 _)
                exact le_mul_of_one_le_right (pow_nonneg hB0 m) hB1
        · have hv1' : p.hv (i + 1) = false := by simpa using hv1
          rw [if_neg (by simp [hv1']), mul_one] at hih
          rw [if_neg (by simp [hv1'])] at hfty
          calc tb.f (tyK4D p D i) * Pf (fun j => tb.f (tyK4D p D j)) m (i + 1)
              ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) * Pf (fun j => tb.f (tyK4D p D j)) m (i + 1) :=
                mul_le_mul_of_nonneg_right hfty hP0
            _ ≤ tb.f ((0 : Fin 42), (0 : Fin 13)) * (tb.f ((0 : Fin 42), (0 : Fin 13)) ^ m *
                ((blocksAuxD p D k m (i + 1)).map (stretchFac tb)).prod) :=
                mul_le_mul_of_nonneg_left hih hB0
            _ = _ := by ring

/-- The product of `f` over the whole stage-2 line (quiet cut), zeroed sites allowed and any first site: at most
`f_B ^ 2047 * f_Bp` times, per maximal heavy stretch, `f_BK` times the stretch product. -/
theorem Pf_tyK4D_le' (tb : CertTable TyK4) (hf1 : ∀ t, 1 ≤ tb.f t) (hZ1 : tb.f ((1 : Fin 42), (0 : Fin 13)) ≤ 1)
    (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false) :
    Pf (fun j => tb.f (tyK4D p D j)) 2048 0 ≤
      tb.f ((0 : Fin 42), (0 : Fin 13)) ^ 2047 * tb.f ((38 : Fin 42), (0 : Fin 13)) *
        ((blocksInD p D 2047 0).map (stretchFac tb)).prod := by
  have hBp1 : 1 ≤ tb.f ((38 : Fin 42), (0 : Fin 13)) := hf1 _
  have h47 : tb.f (tyK4D p D 2047) ≤ tb.f ((38 : Fin 42), (0 : Fin 13)) := by
    obtain ⟨a2, a1 | a1⟩ := tyK4D_2047_val p D hq7 hq8
    · rw [tyK4_ext (s := ((1 : Fin 42), (0 : Fin 13))) a1 a2]; exact le_trans hZ1 hBp1
    · rw [tyK4_ext (s := ((38 : Fin 42), (0 : Fin 13))) a1 a2]
  have hmain := Pf_tyK4D_le_aux' tb hf1 hZ1 p D hD 2047 2047 0 le_rfl (by norm_num) hq7 (Or.inl rfl)
  have hmain' : Pf (fun j => tb.f (tyK4D p D j)) 2047 0 ≤
      tb.f ((0 : Fin 42), (0 : Fin 13)) ^ 2047 * ((blocksAuxD p D 2047 2047 0).map (stretchFac tb)).prod := by
    refine le_trans ?_ hmain
    apply le_mul_of_one_le_right (Pf_tyK4D_nonneg tb hf1 p D 2047 0)
    split_ifs
    · exact hf1 _
    · exact le_rfl
  have h1 : Pf (fun j => tb.f (tyK4D p D j)) 1 (0 + 2047) = tb.f (tyK4D p D 2047) := by
    simp [Pf]
  rw [show (2048 : ℕ) = 2047 + 1 by norm_num, Pf_add (fun j => tb.f (tyK4D p D j)) 2047 1 0, h1]
  unfold blocksInD
  have hBp0 : 0 ≤ tb.f ((38 : Fin 42), (0 : Fin 13)) := le_trans zero_le_one hBp1
  calc Pf (fun j => tb.f (tyK4D p D j)) 2047 0 * tb.f (tyK4D p D 2047)
      ≤ (tb.f ((0 : Fin 42), (0 : Fin 13)) ^ 2047 * ((blocksAuxD p D 2047 2047 0).map (stretchFac tb)).prod) *
          tb.f ((38 : Fin 42), (0 : Fin 13)) :=
        mul_le_mul hmain' h47 (le_trans zero_le_one (hf1 _)) (le_trans (Pf_tyK4D_nonneg tb hf1 p D 2047 0) hmain')
    _ = _ := by ring

/-! ### Isolated, non-doubled heavy sites are plain singleton stretches -/

/-- An isolated heavy site of the window at offset `d`, not doubled. -/
def isoAtD (p : Pat) (D : ℕ → Bool) (i d : ℕ) : Prop :=
  p.hv (i + d) = true ∧ p.hv (i + d + 1) = false ∧ (d = 0 ∨ p.hv (i + d - 1) = false) ∧ D (i + d) = false

instance (p : Pat) (D : ℕ → Bool) (i d : ℕ) : Decidable (isoAtD p D i d) := by unfold isoAtD; infer_instance

/-- The number of isolated non-doubled heavy sites of the window `[i, i + m)`. -/
def isoCntD (p : Pat) (D : ℕ → Bool) (m i : ℕ) : ℕ := ∑ d ∈ Finset.range m, if isoAtD p D i d then 1 else 0

theorem dposIn_one_nil (D : ℕ → Bool) (i : ℕ) (hDi : D i = false) : dposIn D 1 i = [] := by
  unfold dposIn
  rw [List.range_one]
  simp [hDi]

/-- Every isolated non-doubled heavy site of a window is a plain singleton stretch. -/
theorem isoCntD_le_cnt1D (p : Pat) (D : ℕ → Bool) : ∀ k m i, m ≤ k → isoCntD p D m i ≤ cnt1D (blocksAuxD p D k m i) := by
  intro k
  induction k with
  | zero =>
    intro m i hm
    have : m = 0 := by omega
    subst this
    simp [blocksAuxD, isoCntD, cnt1D]
  | succ k ih =>
    intro m i hm
    cases m with
    | zero => simp [blocksAuxD, isoCntD, cnt1D]
    | succ m =>
      by_cases hv : p.hv i = true
      · obtain ⟨L, hLdef⟩ : ∃ L, hrCap p (m + 1) i = L := ⟨_, rfl⟩
        have hL1 : 0 < L := hLdef ▸ (hrCap_pos_iff p m i).2 hv
        have hLle : L ≤ m + 1 := hLdef ▸ hrCap_le p (m + 1) i
        obtain ⟨hspec1, _⟩ := hrCap_spec p (m + 1) i
        rw [hLdef] at hspec1
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = (L, dposIn D L i) :: blocksAuxD p D k (m + 1 - L) (i + L) := by
          simp [blocksAuxD, hv, hLdef]
        rw [hblk]
        simp only [cnt1D]
        unfold isoCntD
        have hsplit := Finset.sum_range_add (fun d => if isoAtD p D i d then 1 else 0) L (m + 1 - L)
        rw [show L + (m + 1 - L) = m + 1 by omega] at hsplit
        rw [hsplit]
        apply Nat.add_le_add
        · by_cases hL : L = 1
          · subst hL
            rw [Finset.sum_range_one]
            by_cases hiso : isoAtD p D i 0
            · rw [if_pos hiso]
              obtain ⟨-, -, -, hDi⟩ := hiso
              rw [Nat.add_zero] at hDi
              rw [if_pos ⟨rfl, dposIn_one_nil D i hDi⟩]
            · rw [if_neg hiso]; exact Nat.zero_le _
          · rw [Finset.sum_eq_zero]
            · exact Nat.zero_le _
            intro d hd
            rw [Finset.mem_range] at hd
            rw [if_neg]
            rintro ⟨_, hnext, hprev, _⟩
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
            obtain ⟨ha, hb, hc, hd⟩ := h1
            refine h2 ⟨?_, ?_, ?_, ?_⟩
            · rw [show i + L + d = i + (L + d) by omega]; exact ha
            · rw [show i + L + d + 1 = i + (L + d) + 1 by omega]; exact hb
            · rcases Nat.eq_zero_or_pos d with hd0 | hd0
              · left; exact hd0
              · right
                rcases hc with hc | hc
                · omega
                · rw [show i + L + d - 1 = i + (L + d) - 1 by omega]; exact hc
            · rw [show i + L + d = i + (L + d) by omega]; exact hd
          · exact Nat.zero_le _
          · exact le_refl 0
      · have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAuxD p D (k + 1) (m + 1) i = blocksAuxD p D k m (i + 1) := by simp [blocksAuxD, hv']
        rw [hblk]
        unfold isoCntD
        have hsplit := Finset.sum_range_add (fun d => if isoAtD p D i d then 1 else 0) 1 m
        rw [show 1 + m = m + 1 by omega] at hsplit
        rw [hsplit, Finset.sum_range_one]
        have h0 : ¬ isoAtD p D i 0 := by
          rintro ⟨ha, _, _, _⟩
          rw [Nat.add_zero, hv'] at ha
          exact Bool.noConfusion ha
        rw [if_neg h0, zero_add]
        refine le_trans (Finset.sum_le_sum ?_) (ih m (i + 1) (by omega))
        intro d _
        split_ifs with h1 h2
        · exact le_refl 1
        · exfalso
          obtain ⟨ha, hb, hc, hd⟩ := h1
          refine h2 ⟨?_, ?_, ?_, ?_⟩
          · rw [show i + 1 + d = i + (1 + d) by omega]; exact ha
          · rw [show i + 1 + d + 1 = i + (1 + d) + 1 by omega]; exact hb
          · rcases Nat.eq_zero_or_pos d with hd0 | hd0
            · left; exact hd0
            · right
              rcases hc with hc | hc
              · omega
              · rw [show i + 1 + d - 1 = i + (1 + d) - 1 by omega]; exact hc
          · rw [show i + 1 + d = i + (1 + d) by omega]; exact hd
        · exact Nat.zero_le _
        · exact le_refl 0

/-! ### The stage-2 line pattern from a heavy set -/

/-- With the zeroed sites off the heavy set, the heavy indicator of the pattern is membership in `H`. -/
theorem linePatZ_hv_eq (H : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (hcs : ∀ v ∈ cs, v ∉ H) (c : ZMod 2049) (j : ℕ) :
    (linePatZ H cs c).hv j = decide (c + (j : ZMod 2049) ∈ H) := by
  rw [linePatZ_hv]
  by_cases h : c + (j : ZMod 2049) ∈ H
  · have : c + (j : ZMod 2049) ∉ cs := fun hc => hcs _ hc h
    simp [h, this]
  · simp [h]

theorem blocksInD_linePatZ_sum (H Dset : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (hcs : ∀ v ∈ cs, v ∉ H)
    (c : ZMod 2049) (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H) :
    ((blocksInD (linePatZ H cs c) (lineDbl Dset c) 2047 0).map Prod.fst).sum = H.card := by
  unfold blocksInD
  rw [blocksAuxD_sum (linePatZ H cs c) (lineDbl Dset c) 2047 2047 0 le_rfl]
  unfold hvCnt
  rw [← sum_ind_eq_card H c h7 h8]
  apply Finset.sum_congr rfl
  intro d _
  rw [linePatZ_hv_eq H cs hcs, Nat.zero_add]
  simp

/-- The isolated non-doubled members of the heavy set are plain singleton stretches of the line. -/
theorem card_le_cnt1D_blocksInD (H Dset Rt : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (hcs : ∀ v ∈ cs, v ∉ H)
    (c : ZMod 2049) (hsub : Rt ⊆ H) (hRD : ∀ r ∈ Rt, r ∉ Dset)
    (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H)
    (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) :
    Rt.card ≤ cnt1D (blocksInD (linePatZ H cs c) (lineDbl Dset c) 2047 0) := by
  unfold blocksInD
  refine le_trans ?_ (isoCntD_le_cnt1D (linePatZ H cs c) (lineDbl Dset c) 2047 2047 0 le_rfl)
  rw [← sum_ind_eq_card Rt c (fun h => h7 (hsub h)) (fun h => h8 (hsub h))]
  unfold isoCntD
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_range] at hd
  split_ifs with h1 h2
  · exact le_refl 1
  · exfalso
    obtain ⟨hn, hp⟩ := hiso _ h1
    refine h2 ⟨?_, ?_, ?_, ?_⟩
    · rw [linePatZ_hv_eq H cs hcs, Nat.zero_add]
      exact decide_eq_true (hsub h1)
    · rw [linePatZ_hv_eq H cs hcs, Nat.zero_add]
      have e : c + ((d + 1 : ℕ) : ZMod 2049) = c + (d : ZMod 2049) + 1 := by push_cast; ring
      rw [e]
      exact decide_eq_false hn
    · rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · left; exact hd0
      · right
        rw [linePatZ_hv_eq H cs hcs, Nat.zero_add]
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have e : c + (d' : ZMod 2049) = c + ((d' + 1 : ℕ) : ZMod 2049) - 1 := by push_cast; ring
        rw [Nat.add_sub_cancel, e]
        exact decide_eq_false hp
    · rw [Nat.zero_add]
      simp only [lineDbl, decide_eq_false_iff_not, not_and]
      intro _ hmem
      exact hRD _ h1 hmem
  · exact Nat.zero_le _
  · exact le_refl 0

/-! ### The stage-2 line at s10: certificate product times ratio -/

theorem K4s10_f_one : ∀ t : TyK4, 1 ≤ certTblK4s10.f t := hf1_K4s10
theorem K4s10_f_Z : certTblK4s10.f ((1 : Fin 42), (0 : Fin 13)) ≤ 1 := by decide +kernel
theorem K4s10_th_le : ∀ t : TyK4, certTblK4s10.th t ≤ 116 / 10 := by decide +kernel
theorem K4s10_f_CB : certTblK4s10.f cbK4 = 100001 / 100000 := by unfold cbK4; decide +kernel

/-- The product of `f` along any quiet-cut stage-2 line at s10 is at most `9 / 10 * 6 ^ R * kappa_10 ^ N`: the heavy set
`H` (`card H <= N + R + card Rt`, `R >= 1` runs, `Rt` at most `2` isolated non-doubled root kids), the doubled set `Dset`
(inside `H`, pairwise at distance `0` or `2`), the zeroed list `cs` off `H`, the cut `c` with `c + 2047`, `c + 2048` off
`H`. -/
theorem Pf_line_s10 (H Dset Rt : Finset (ZMod 2049)) (hDH : ∀ v ∈ Dset, v ∈ H)
    (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (hsub : Rt ⊆ H) (hRD : ∀ r ∈ Rt, r ∉ Dset)
    (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) (N R : ℕ) (hcard : H.card ≤ N + R + Rt.card) (hR : 1 ≤ R)
    (hrho : Rt.card ≤ 2) (cs : List (ZMod 2049)) (hcs : ∀ v ∈ cs, v ∉ H) (c : ZMod 2049)
    (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H) :
    Pf (fun j => certTblK4s10.f (tyK4D (linePatZ H cs c) (lineDbl Dset c) j)) 2048 0 ≤ 9 / 10 * 6 ^ R * kapD10 ^ N := by
  have hD : DblOk (linePatZ H cs c) (lineDbl Dset c) :=
    dblOk_line H Dset cs c (fun v hv => ⟨hDH v hv, fun hc => hcs v hc (hDH v hv)⟩) hD2
  have hq7 : (linePatZ H cs c).hv 2047 = false := by rw [linePatZ_hv_false]; exact Or.inl h7
  have hq8 : (linePatZ H cs c).hv 2048 = false := by rw [linePatZ_hv_false]; exact Or.inl h8
  have hPf := Pf_tyK4D_le' certTblK4s10 K4s10_f_one K4s10_f_Z _ _ hD hq7 hq8
  rw [K4s10_f_B, K4s10_f_Bp] at hPf
  have hratio := ratio_K4s10 (blocksInD (linePatZ H cs c) (lineDbl Dset c) 2047 0)
    (blocksAuxD_good _ _ hD 2047 2047 0) (blocksAuxD_pos _ _ 2047 2047 0) N R Rt.card
    (by rw [blocksInD_linePatZ_sum H Dset cs hcs c h7 h8]; exact hcard) hR hrho
    (card_le_cnt1D_blocksInD H Dset Rt cs hcs c hsub hRD h7 h8 hiso)
  rw [K4s10_f_B, K4s10_f_Bp] at hratio
  exact le_trans hPf hratio

/-- Stage 2, s10, the form (b) accounting on a line: a heavy set `H` of at most `N + R + card Rt` sites (`N` the total run
length, `R >= 1` runs, `Rt` at most `2` isolated non-doubled root kids), the doubled set `Dset` inside `H` (pairwise at
distance `0` or `2`), small (`7 card H < 2049`), activities at most `a_D` on `Dset`, `a_K` on the rest of `H`, `a_B` off
`H`, and four window sites `c1 .. c4` with `c_k` and `c_k - 1` off `H`: some cut `c` has both
`6 cutB <= 6 * (91 / 100) * 6 ^ R * kappa_10 ^ N` (for the rows where the window is met) and
`cutB + 5 (forced_1 + forced_2 + forced_3 + forced_4) <= 91 / 100 * 6 ^ R * kappa_10 ^ N` (the form (b) value on the
rows where it is not). -/
theorem stage2_K4s10 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset Rt : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (hsub : Rt ⊆ H)
    (hRD : ∀ r ∈ Rt, r ∉ Dset) (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) (hH : 7 * H.card < 2049) (N R : ℕ)
    (hcard : H.card ≤ N + R + Rt.card) (hR : 1 ≤ R) (hrho : Rt.card ≤ 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 132021973 / 25000000) (hdb : ∀ v ∈ Dset, act v ≤ 2640435429 / 250000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 4031 / 250000000) (c1 c2 c3 c4 : ZMod 2049)
    (hw1 : c1 ∉ H) (hw2 : c2 ∉ H) (hw3 : c3 ∉ H) (hw4 : c4 ∉ H)
    (hm1 : c1 - 1 ∉ H) (hm2 : c2 - 1 ∉ H) (hm3 : c3 - 1 ∉ H) (hm4 : c4 - 1 ∉ H) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 91 / 100 * 6 ^ R * kapD10 ^ N ∧
      cutB (8628 / 100000) act c + 5 * (forcedB (8628 / 100000) act [] c1 + forcedB (8628 / 100000) act [c1] c2 +
        forcedB (8628 / 100000) act [c1, c2] c3 + forcedB (8628 / 100000) act [c1, c2, c3] c4) ≤
        91 / 100 * 6 ^ R * kapD10 ^ N := by
  obtain ⟨c, h7, h8, h0, h1⟩ := exists_cut_K3 H hH
  refine ⟨c, ?_⟩
  have hX0 : (0 : ℚ) ≤ 6 ^ R * kapD10 ^ N := by unfold kapD10; positivity
  set X : ℚ := 6 ^ R * kapD10 ^ N with hX
  -- the main cut
  have hcut := cutB_le_K4Ds10 hact H Dset hDH hD2 hhv hdb hbg c h7 h8
  have hPf := Pf_line_s10 H Dset Rt hDH hD2 hsub hRD hiso N R hcard hR hrho [] (fun v hv => absurd hv List.not_mem_nil) c h7 h8
  have hc1 : c - 1 = c + ((2048 : ℕ) : ZMod 2049) := by
    have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    have e : c + ((2048 : ℕ) : ZMod 2049) = c - 1 + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
    rw [e, this, add_zero]
  have hbg' : act (c - 1) ≤ 4031 / 250000000 := by rw [hc1]; exact hbg _ h8
  have hfront : 1 + act (c - 1) * certTblK4s10.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s10.f cbK4 ≤
      1 + (4031 / 250000000) * (116 / 10) * (100001 / 100000) := by
    rw [K4s10_f_CB]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hbg' (K4s10_th_le _) (K4s10_th_nonneg _) (by norm_num)
  have hfront0 : 0 ≤ 1 + act (c - 1) * certTblK4s10.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s10.f cbK4 := by
    have := K4s10_th_nonneg (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0)
    have := K4s10_f_one cbK4
    have := hact (c - 1)
    positivity
  have hC : cutB (8628 / 100000) act c ≤ 9 / 10 * X * (1 + (4031 / 250000000) * (116 / 10) * (100001 / 100000)) := by
    refine le_trans hcut (mul_le_mul ?_ hfront hfront0 (by positivity))
    rw [hX, ← mul_assoc]; exact hPf
  -- the forced terms
  have hforced : ∀ (cs : List (ZMod 2049)) (ck : ZMod 2049), (∀ v ∈ cs, v ∉ H) → ck ∉ H → ck - 1 ∉ H →
      forcedB (8628 / 100000) act cs ck ≤ (4031 / 250000000) * ((116 / 10) * (9 / 10 * X * (100001 / 100000))) := by
    intro cs ck hcs hck hckm
    have h7' : ck + 1 + ((2047 : ℕ) : ZMod 2049) ∉ H := by
      have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
      have e : ck + 1 + ((2047 : ℕ) : ZMod 2049) = ck - 1 + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
      rw [e, this, add_zero]; exact hckm
    have h8' : ck + 1 + ((2048 : ℕ) : ZMod 2049) ∉ H := by
      have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
      have e : ck + 1 + ((2048 : ℕ) : ZMod 2049) = ck + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
      rw [e, this, add_zero]; exact hck
    have hf := forcedB_le_K4Ds10 hact H Dset hDH hD2 hhv hdb hbg cs hcs ck hck h7'
    have hPf' := Pf_line_s10 H Dset Rt hDH hD2 hsub hRD hiso N R hcard hR hrho cs hcs (ck + 1) h7' h8'
    rw [K4s10_f_CB] at hf
    refine le_trans hf ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hth := K4s10_th_le (tyK4D (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) 0)
    have hP0 := Pf_tyK4D_nonneg certTblK4s10 K4s10_f_one (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) 2048 0
    refine mul_le_mul hth ?_ (by positivity) (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    rw [hX, ← mul_assoc]; exact hPf'
  have hf1 := hforced [] c1 (fun v hv => absurd hv List.not_mem_nil) hw1 hm1
  have hf2 := hforced [c1] c2 (by intro v hv; simp at hv; subst hv; exact hw1) hw2 hm2
  have hf3 := hforced [c1, c2] c3 (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) hw3 hm3
  have hf4 := hforced [c1, c2, c3] c4 (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption) hw4 hm4
  constructor
  · refine le_trans hC ?_
    rw [hX]; nlinarith [hX0]
  · have : cutB (8628 / 100000) act c + 5 * (forcedB (8628 / 100000) act [] c1 + forcedB (8628 / 100000) act [c1] c2 +
        forcedB (8628 / 100000) act [c1, c2] c3 + forcedB (8628 / 100000) act [c1, c2, c3] c4) ≤
        9 / 10 * X * (1 + (4031 / 250000000) * (116 / 10) * (100001 / 100000)) +
          5 * (4 * ((4031 / 250000000) * ((116 / 10) * (9 / 10 * X * (100001 / 100000))))) := by
      linarith
    refine le_trans this ?_
    rw [hX]; nlinarith [hX0]

theorem K4s16_f_one : ∀ t : TyK4, 1 ≤ certTblK4s16.f t := hf1_K4s16
theorem K4s16_f_Z : certTblK4s16.f ((1 : Fin 42), (0 : Fin 13)) ≤ 1 := by decide +kernel
theorem K4s16_th_le : ∀ t : TyK4, certTblK4s16.th t ≤ 116 / 10 := by decide +kernel
theorem K4s16_f_CB : certTblK4s16.f cbK4 = 100001 / 100000 := by unfold cbK4; decide +kernel

/-- The product of `f` along any quiet-cut stage-2 line at s16 is at most `9 / 10 * 6 ^ R * kappa_16 ^ N`: the heavy set
`H` (`card H <= N + R + card Rt`, `R >= 1` runs, `Rt` at most `2` isolated non-doubled root kids), the doubled set `Dset`
(inside `H`, pairwise at distance `0` or `2`), the zeroed list `cs` off `H`, the cut `c` with `c + 2047`, `c + 2048` off
`H`. -/
theorem Pf_line_s16 (H Dset Rt : Finset (ZMod 2049)) (hDH : ∀ v ∈ Dset, v ∈ H)
    (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (hsub : Rt ⊆ H) (hRD : ∀ r ∈ Rt, r ∉ Dset)
    (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) (N R : ℕ) (hcard : H.card ≤ N + R + Rt.card) (hR : 1 ≤ R)
    (hrho : Rt.card ≤ 2) (cs : List (ZMod 2049)) (hcs : ∀ v ∈ cs, v ∉ H) (c : ZMod 2049)
    (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H) :
    Pf (fun j => certTblK4s16.f (tyK4D (linePatZ H cs c) (lineDbl Dset c) j)) 2048 0 ≤ 9 / 10 * 6 ^ R * kapD16 ^ N := by
  have hD : DblOk (linePatZ H cs c) (lineDbl Dset c) :=
    dblOk_line H Dset cs c (fun v hv => ⟨hDH v hv, fun hc => hcs v hc (hDH v hv)⟩) hD2
  have hq7 : (linePatZ H cs c).hv 2047 = false := by rw [linePatZ_hv_false]; exact Or.inl h7
  have hq8 : (linePatZ H cs c).hv 2048 = false := by rw [linePatZ_hv_false]; exact Or.inl h8
  have hPf := Pf_tyK4D_le' certTblK4s16 K4s16_f_one K4s16_f_Z _ _ hD hq7 hq8
  rw [K4s16_f_B, K4s16_f_Bp] at hPf
  have hratio := ratio_K4s16 (blocksInD (linePatZ H cs c) (lineDbl Dset c) 2047 0)
    (blocksAuxD_good _ _ hD 2047 2047 0) (blocksAuxD_pos _ _ 2047 2047 0) N R Rt.card
    (by rw [blocksInD_linePatZ_sum H Dset cs hcs c h7 h8]; exact hcard) hR hrho
    (card_le_cnt1D_blocksInD H Dset Rt cs hcs c hsub hRD h7 h8 hiso)
  rw [K4s16_f_B, K4s16_f_Bp] at hratio
  exact le_trans hPf hratio

/-- Stage 2, s16, the form (b) accounting on a line: a heavy set `H` of at most `N + R + card Rt` sites (`N` the total run
length, `R >= 1` runs, `Rt` at most `2` isolated non-doubled root kids), the doubled set `Dset` inside `H` (pairwise at
distance `0` or `2`), small (`7 card H < 2049`), activities at most `a_D` on `Dset`, `a_K` on the rest of `H`, `a_B` off
`H`, and four window sites `c1 .. c4` with `c_k` and `c_k - 1` off `H`: some cut `c` has both
`6 cutB <= 6 * (91 / 100) * 6 ^ R * kappa_16 ^ N` (for the rows where the window is met) and
`cutB + 5 (forced_1 + forced_2 + forced_3 + forced_4) <= 91 / 100 * 6 ^ R * kappa_16 ^ N` (the form (b) value on the
rows where it is not). -/
theorem stage2_K4s16 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset Rt : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (hsub : Rt ⊆ H)
    (hRD : ∀ r ∈ Rt, r ∉ Dset) (hiso : ∀ r ∈ Rt, r + 1 ∉ H ∧ r - 1 ∉ H) (hH : 7 * H.card < 2049) (N R : ℕ)
    (hcard : H.card ≤ N + R + Rt.card) (hR : 1 ≤ R) (hrho : Rt.card ≤ 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 22925147 / 5000000) (hdb : ∀ v ∈ Dset, act v ≤ 45850293 / 5000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 1 / 5000000) (c1 c2 c3 c4 : ZMod 2049)
    (hw1 : c1 ∉ H) (hw2 : c2 ∉ H) (hw3 : c3 ∉ H) (hw4 : c4 ∉ H)
    (hm1 : c1 - 1 ∉ H) (hm2 : c2 - 1 ∉ H) (hm3 : c3 - 1 ∉ H) (hm4 : c4 - 1 ∉ H) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 91 / 100 * 6 ^ R * kapD16 ^ N ∧
      cutB (8628 / 100000) act c + 5 * (forcedB (8628 / 100000) act [] c1 + forcedB (8628 / 100000) act [c1] c2 +
        forcedB (8628 / 100000) act [c1, c2] c3 + forcedB (8628 / 100000) act [c1, c2, c3] c4) ≤
        91 / 100 * 6 ^ R * kapD16 ^ N := by
  obtain ⟨c, h7, h8, h0, h1⟩ := exists_cut_K3 H hH
  refine ⟨c, ?_⟩
  have hX0 : (0 : ℚ) ≤ 6 ^ R * kapD16 ^ N := by unfold kapD16; positivity
  set X : ℚ := 6 ^ R * kapD16 ^ N with hX
  -- the main cut
  have hcut := cutB_le_K4Ds16 hact H Dset hDH hD2 hhv hdb hbg c h7 h8
  have hPf := Pf_line_s16 H Dset Rt hDH hD2 hsub hRD hiso N R hcard hR hrho [] (fun v hv => absurd hv List.not_mem_nil) c h7 h8
  have hc1 : c - 1 = c + ((2048 : ℕ) : ZMod 2049) := by
    have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    have e : c + ((2048 : ℕ) : ZMod 2049) = c - 1 + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
    rw [e, this, add_zero]
  have hbg' : act (c - 1) ≤ 1 / 5000000 := by rw [hc1]; exact hbg _ h8
  have hfront : 1 + act (c - 1) * certTblK4s16.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s16.f cbK4 ≤
      1 + (1 / 5000000) * (116 / 10) * (100001 / 100000) := by
    rw [K4s16_f_CB]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hbg' (K4s16_th_le _) (K4s16_th_nonneg _) (by norm_num)
  have hfront0 : 0 ≤ 1 + act (c - 1) * certTblK4s16.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s16.f cbK4 := by
    have := K4s16_th_nonneg (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0)
    have := K4s16_f_one cbK4
    have := hact (c - 1)
    positivity
  have hC : cutB (8628 / 100000) act c ≤ 9 / 10 * X * (1 + (1 / 5000000) * (116 / 10) * (100001 / 100000)) := by
    refine le_trans hcut (mul_le_mul ?_ hfront hfront0 (by positivity))
    rw [hX, ← mul_assoc]; exact hPf
  -- the forced terms
  have hforced : ∀ (cs : List (ZMod 2049)) (ck : ZMod 2049), (∀ v ∈ cs, v ∉ H) → ck ∉ H → ck - 1 ∉ H →
      forcedB (8628 / 100000) act cs ck ≤ (1 / 5000000) * ((116 / 10) * (9 / 10 * X * (100001 / 100000))) := by
    intro cs ck hcs hck hckm
    have h7' : ck + 1 + ((2047 : ℕ) : ZMod 2049) ∉ H := by
      have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
      have e : ck + 1 + ((2047 : ℕ) : ZMod 2049) = ck - 1 + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
      rw [e, this, add_zero]; exact hckm
    have h8' : ck + 1 + ((2048 : ℕ) : ZMod 2049) ∉ H := by
      have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
      have e : ck + 1 + ((2048 : ℕ) : ZMod 2049) = ck + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
      rw [e, this, add_zero]; exact hck
    have hf := forcedB_le_K4Ds16 hact H Dset hDH hD2 hhv hdb hbg cs hcs ck hck h7'
    have hPf' := Pf_line_s16 H Dset Rt hDH hD2 hsub hRD hiso N R hcard hR hrho cs hcs (ck + 1) h7' h8'
    rw [K4s16_f_CB] at hf
    refine le_trans hf ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hth := K4s16_th_le (tyK4D (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) 0)
    have hP0 := Pf_tyK4D_nonneg certTblK4s16 K4s16_f_one (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) 2048 0
    refine mul_le_mul hth ?_ (by positivity) (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    rw [hX, ← mul_assoc]; exact hPf'
  have hf1 := hforced [] c1 (fun v hv => absurd hv List.not_mem_nil) hw1 hm1
  have hf2 := hforced [c1] c2 (by intro v hv; simp at hv; subst hv; exact hw1) hw2 hm2
  have hf3 := hforced [c1, c2] c3 (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) hw3 hm3
  have hf4 := hforced [c1, c2, c3] c4 (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption) hw4 hm4
  constructor
  · refine le_trans hC ?_
    rw [hX]; nlinarith [hX0]
  · have : cutB (8628 / 100000) act c + 5 * (forcedB (8628 / 100000) act [] c1 + forcedB (8628 / 100000) act [c1] c2 +
        forcedB (8628 / 100000) act [c1, c2] c3 + forcedB (8628 / 100000) act [c1, c2, c3] c4) ≤
        9 / 10 * X * (1 + (1 / 5000000) * (116 / 10) * (100001 / 100000)) +
          5 * (4 * ((1 / 5000000) * ((116 / 10) * (9 / 10 * X * (100001 / 100000))))) := by
      linarith
    refine le_trans this ?_
    rw [hX]; nlinarith [hX0]

#print axioms Pf_tyK4D_le'
#print axioms isoCntD_le_cnt1D
#print axioms card_le_cnt1D_blocksInD
#print axioms Pf_line_s10
#print axioms stage2_K4s10
#print axioms Pf_line_s16
#print axioms stage2_K4s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
