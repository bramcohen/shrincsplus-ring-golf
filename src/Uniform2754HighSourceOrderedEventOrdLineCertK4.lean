import Uniform2754HighSourceOrderedEventOrdLineTypeK4D
import Uniform2754HighSourceOrderedEventOrdLineCertK3
import Uniform2754HighSourceOrderedEventOrdSliceAssembly
import Uniform2754HighSourceOrderedEventOrdForcedLine
/-!
The K4 certificate along the stage-2 typed line, cut and forced terms (danieljperry-c1).
DRAFT, checked standalone against the real K4 tables with Amine's `forced_line_le` (OrdForcedLine 6170930cf) assumed
(not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.
Imports OrdLineTypeK4D (`tyK4D`, `tyK4D_sc`), OrdLineCertK3 (`cutB_le_table_small`), OrdSliceAssembly (`forcedB`,
`zeroAt`) and OrdForcedLine (`forced_line_le`).

`table_hO` / `table_hE`: the `O` and `E` clauses of the small-cut bound from a typed line (the inner step of
`cutB_le_table_small`).  `forcedB_le_table`: Amine's `forced_line_le` in table form, `forcedB u act cs ck <= bg * (th (ty 0) *
(Pf * f (ty 2048)))` along the line cut at `ck + 1` typed against the table for the zeroed activity.  `ok3_tyK4D`: every
consecutive triple of the stage-2 typing passes the table (grammar triples by `tyK4D_sc`, the cut triple by `okCbK4`).
`cutB_le_K4D` / `forcedB_le_K4D`: the two bounds along `tyK4D`.  `linePatZ H cs c` / `lineDbl Dset c`: the pattern and
the doubled positions of the line from `c` (heavy on `H`, zeroed on `cs`, doubled on `Dset`, inside the line);
`dblOk_line`: the `DblOk` side conditions from the chain-value conditions.  `act_le_tyK4D`: the zeroed activities are
bounded by the table through the types (doubled sites by `aD`, other heavy sites by `aK`, zeroed sites `0`, the rest by
`bg`).  `cutB_le_K4Ds10/16`, `forcedB_le_K4Ds10/16`: the bounds with the s10 / s16 tables.  The doubled activity is
`2 kapt + aB = 2 aK - aB`, the table value of `DS` / `DL` (`2640435429 / 250000000` at s10).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The cut hypotheses of the small-cut bound from a typed line -/

/-- The `O` clauses of the small-cut bound along a line typed by `ty`, from the table triples. -/
theorem table_hO {act : ZMod 2049 → ℚ} (u : ℚ) (c : ZMod 2049) {T : Type} (tb : CertTable T) (ty : ℕ → T)
    (hth0 : ∀ t, 0 ≤ tb.th t) (hty : ∀ j : ℕ, j < 2048 → act (c + (j : ZMod 2049)) ≤ tb.act (ty j))
    (h48 : 1 ≤ tb.act (ty 2048)) (h3 : ∀ j : ℕ, j ≤ 2048 → tb.ok3 u (ty j) (ty (j + 1)) (ty (j + 2))) :
    ∀ j : ℕ, j ≤ 2048 → 1 + (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0) * tb.th (ty (j + 1)) ≤
      tb.th (ty j) * tb.f (ty j) := by
  intro j hj
  have hA' : (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then (1 : ℚ) else 0) ≤ tb.act (ty j) := by
    split_ifs with h1 h2
    · exact hty j h1
    · subst h2; exact h48
    · omega
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA' (hth0 _))) (h3 j hj).2.2.1

/-- The `E` clauses of the small-cut bound along a line typed by `ty`, from the table triples. -/
theorem table_hE {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049) {T : Type}
    (tb : CertTable T) (ty : ℕ → T) (hact0 : ∀ t, 0 ≤ tb.act t) (hth0 : ∀ t, 0 ≤ tb.th t)
    (hty : ∀ j : ℕ, j < 2048 → act (c + (j : ZMod 2049)) ≤ tb.act (ty j))
    (h48 : 1 ≤ tb.act (ty 2048)) (h3 : ∀ j : ℕ, j ≤ 2048 → tb.ok3 u (ty j) (ty (j + 1)) (ty (j + 2))) :
    ∀ j : ℕ, j ≤ 2048 → tb.f (ty (j + 1)) + u * (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0) *
      (if j + 1 < 2048 then act (c + ((j + 1 : ℕ) : ZMod 2049)) else if j + 1 = 2048 then 1 else 0) * tb.th (ty (j + 2)) ≤
      tb.f (ty j) * tb.f (ty (j + 1)) := by
  have hA' : ∀ j : ℕ, (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then (1 : ℚ) else 0) ≤ tb.act (ty j) := by
    intro j
    split_ifs with h1 h2
    · exact hty j h1
    · subst h2; exact h48
    · exact hact0 _
  have hA'0 : ∀ j : ℕ, (0 : ℚ) ≤ (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then (1 : ℚ) else 0) := by
    intro j
    split_ifs
    · exact hact _
    · norm_num
    · exact le_refl 0
  intro j hj
  refine le_trans (add_le_add le_rfl ?_) (h3 j hj).2.2.2
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (hA' j) hu) (hA' (j + 1)) (hA'0 _) (mul_nonneg hu (hact0 _))) (hth0 _)

/-- The forced term of a window site `ck` with the earlier window sites `cs` zeroed, along the line cut at `ck + 1` typed by
`ty` against the table (Amine's `forced_line_le` in table form): at most `bg` (a bound on the activity of `ck`) times
`th (ty 0) * Pf * f (ty 2048)`. -/
theorem forcedB_le_table {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v)
    (cs : List (ZMod 2049)) (ck : ZMod 2049) {T : Type} (tb : CertTable T) (ty : ℕ → T) (hact0 : ∀ t, 0 ≤ tb.act t)
    (hth0 : ∀ t, 0 ≤ tb.th t) (hty : ∀ j : ℕ, j < 2048 → zeroAt act cs (ck + 1 + (j : ZMod 2049)) ≤ tb.act (ty j))
    (h48 : 1 ≤ tb.act (ty 2048)) (h3 : ∀ j : ℕ, j ≤ 2048 → tb.ok3 u (ty j) (ty (j + 1)) (ty (j + 2)))
    (hf49 : 1 ≤ tb.f (ty 2049)) (hth49 : 1 ≤ tb.th (ty 2049)) (hth50 : 1 ≤ tb.th (ty 2050))
    (bg : ℚ) (hbg : zeroAt act cs ck ≤ bg) :
    forcedB u act cs ck ≤ bg * (tb.th (ty 0) * (Pf (fun j => tb.f (ty j)) 2048 0 * tb.f (ty 2048))) := by
  unfold forcedB
  refine forced_line_le (f := fun j => tb.f (ty j)) (th := fun j => tb.th (ty j)) hu hu1 (zeroAt_nonneg hact cs) ck ?_ ?_
    (table_hO u (ck + 1) tb ty hth0 hty h48 h3) (table_hE hu (zeroAt_nonneg hact cs) (ck + 1) tb ty hact0 hth0 hty h48 h3)
    bg hbg
  · intro j hj
    rcases Nat.lt_or_ge j 2049 with h | h
    · exact (h3 j (by omega)).1
    · have : j = 2049 := by omega
      subst this; exact hf49
  · intro j hj
    rcases Nat.lt_or_ge j 2049 with h | h
    · exact (h3 j (by omega)).2.1
    · rcases Nat.lt_or_ge j 2050 with h' | h'
      · have : j = 2049 := by omega
        subst this; exact hth49
      · have : j = 2050 := by omega
        subst this; exact hth50

/-! ### The K4 table along a line typed by `tyK4D` -/

/-- Every consecutive triple of the stage-2 typing passes the table: the grammar triples by `hok`, the triple at the cut by
the cut clauses. -/
theorem ok3_tyK4D (u : ℚ) (tb : CertTable TyK4) (hok : ∀ t1 t2 t3, CertTriK4 t1 t2 t3 → tb.ok3 u t1 t2 t3)
    (hcb : okCbK4 tb) (hvb : tb.act vbK4 = 0) (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) (hq7 : p.hv 2047 = false)
    (hq8 : p.hv 2048 = false) :
    ∀ j : ℕ, j ≤ 2048 → tb.ok3 u (tyK4D p D j) (tyK4D p D (j + 1)) (tyK4D p D (j + 2)) := by
  have h49 : ∀ j, 2049 ≤ j → tyK4D p D j = vbK4 := by
    intro j hj
    unfold tyK4D; rw [if_neg (by omega), if_pos hj]
  obtain ⟨hf1, hth1, hf2, hth2, hO, hE⟩ := hcb
  intro j hj
  rcases Nat.lt_or_ge j 2048 with h | h
  · exact hok _ _ _ ⟨tyK4D_sc p D hD hq7 hq8 j (by omega), tyK4D_sc p D hD hq7 hq8 (j + 1) (by omega)⟩
  · have hj' : j = 2048 := by omega
    subst hj'
    rw [tyK4D_2048, h49 (2048 + 1) (by norm_num), h49 (2048 + 2) (by norm_num)]
    refine ⟨hf1, hth1, hO, ?_⟩
    rw [hvb]
    simpa using hE

/-- The small-cut bound for a K4 table along a line typed by `tyK4D` (the stage-2 version of `cutB_le_K3`). -/
theorem cutB_le_K4D {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (tb : CertTable TyK4) (hact0 : ∀ t, 0 ≤ tb.act t) (hth0 : ∀ t, 0 ≤ tb.th t)
    (hok : ∀ t1 t2 t3, CertTriK4 t1 t2 t3 → tb.ok3 u t1 t2 t3) (hcb : okCbK4 tb) (hcb1 : 1 ≤ tb.act cbK4)
    (hvb : tb.act vbK4 = 0) (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false)
    (hty : ∀ j : ℕ, j < 2048 → act (c + (j : ZMod 2049)) ≤ tb.act (tyK4D p D j)) :
    cutB u act c ≤ Pf (fun j => tb.f (tyK4D p D j)) 2048 0 * (1 + act (c - 1) * tb.th (tyK4D p D 0) * tb.f cbK4) := by
  obtain ⟨hf1, hth1, hf2, hth2, -, -⟩ := id hcb
  have := cutB_le_table_small hu hu1 hact c tb (tyK4D p D) hact0 hth0 hty (by rw [tyK4D_2048]; exact hcb1)
    (ok3_tyK4D u tb hok hcb hvb p D hD hq7 hq8) (by rw [tyK4D_2049]; exact hf2) (by rw [tyK4D_2049]; exact hth2)
    (by unfold tyK4D; rw [if_neg (by omega), if_pos (by norm_num)]; exact hth2)
  rwa [tyK4D_2048] at this

/-- The forced term along a line typed by `tyK4D` (the stage-2 forced line, Amine's `forced_line_le` with the K4 table). -/
theorem forcedB_le_K4D {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v)
    (cs : List (ZMod 2049)) (ck : ZMod 2049) (tb : CertTable TyK4) (hact0 : ∀ t, 0 ≤ tb.act t) (hth0 : ∀ t, 0 ≤ tb.th t)
    (hok : ∀ t1 t2 t3, CertTriK4 t1 t2 t3 → tb.ok3 u t1 t2 t3) (hcb : okCbK4 tb) (hcb1 : 1 ≤ tb.act cbK4)
    (hvb : tb.act vbK4 = 0) (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false)
    (hty : ∀ j : ℕ, j < 2048 → zeroAt act cs (ck + 1 + (j : ZMod 2049)) ≤ tb.act (tyK4D p D j))
    (bg : ℚ) (hbg : zeroAt act cs ck ≤ bg) :
    forcedB u act cs ck ≤ bg * (tb.th (tyK4D p D 0) * (Pf (fun j => tb.f (tyK4D p D j)) 2048 0 * tb.f cbK4)) := by
  obtain ⟨hf1, hth1, hf2, hth2, -, -⟩ := id hcb
  have := forcedB_le_table hu hu1 hact cs ck tb (tyK4D p D) hact0 hth0 hty (by rw [tyK4D_2048]; exact hcb1)
    (ok3_tyK4D u tb hok hcb hvb p D hD hq7 hq8) (by rw [tyK4D_2049]; exact hf2) (by rw [tyK4D_2049]; exact hth2)
    (by unfold tyK4D; rw [if_neg (by omega), if_pos (by norm_num)]; exact hth2) bg hbg
  rwa [tyK4D_2048] at this

/-! ### Line patterns from a heavy set, a doubled set and a zeroed list -/

/-- The pattern of the line from `c`: heavy where the chain value is in `H`, zeroed where it is in `cs`. -/
def linePatZ (H : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (c : ZMod 2049) : Pat :=
  ⟨fun j => decide (c + (j : ZMod 2049) ∈ H), fun j => decide (c + (j : ZMod 2049) ∈ cs)⟩

/-- The doubled positions of the line from `c` (inside the line, so that the distance-2 property survives the wrap). -/
def lineDbl (Dset : Finset (ZMod 2049)) (c : ZMod 2049) (j : ℕ) : Bool := decide (j < 2047 ∧ c + (j : ZMod 2049) ∈ Dset)

theorem linePatZ_hit (H : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (c : ZMod 2049) (j : ℕ) :
    (linePatZ H cs c).hit j = decide (c + (j : ZMod 2049) ∈ H) := rfl

theorem linePatZ_zero (H : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (c : ZMod 2049) (j : ℕ) :
    (linePatZ H cs c).zero j = decide (c + (j : ZMod 2049) ∈ cs) := rfl

theorem linePatZ_hv (H : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (c : ZMod 2049) (j : ℕ) :
    (linePatZ H cs c).hv j = (decide (c + (j : ZMod 2049) ∈ H) && !decide (c + (j : ZMod 2049) ∈ cs)) := rfl

theorem linePatZ_hv_true (H : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (c : ZMod 2049) (j : ℕ) :
    (linePatZ H cs c).hv j = true ↔ c + (j : ZMod 2049) ∈ H ∧ c + (j : ZMod 2049) ∉ cs := by
  rw [linePatZ_hv]; simp

theorem linePatZ_hv_false (H : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (c : ZMod 2049) (j : ℕ) :
    (linePatZ H cs c).hv j = false ↔ c + (j : ZMod 2049) ∉ H ∨ c + (j : ZMod 2049) ∈ cs := by
  rw [linePatZ_hv]; simp [imp_iff_not_or]

/-- Two positions of the line with chain values at distance `2` are at distance `2`. -/
theorem lineDbl_two (c : ZMod 2049) (j j' : ℕ) (hj : j < 2047) (hj' : j' < 2047)
    (h : c + (j : ZMod 2049) = c + (j' : ZMod 2049) + 2) : j = j' + 2 := by
  have h' : ((j : ℕ) : ZMod 2049) = ((j' + 2 : ℕ) : ZMod 2049) := by
    push_cast
    have h2 : c + (j : ZMod 2049) = c + ((j' : ZMod 2049) + 2) := by rw [h, add_assoc]
    exact add_left_cancel h2
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact h'

/-- The doubled-site conditions along the line: every doubled chain value is heavy and not zeroed, and two doubled chain
values are equal or at distance `2`. -/
theorem dblOk_line (H Dset : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (c : ZMod 2049)
    (hDH : ∀ v ∈ Dset, v ∈ H ∧ v ∉ cs) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) :
    DblOk (linePatZ H cs c) (lineDbl Dset c) := by
  constructor
  · intro j hj
    simp only [lineDbl, decide_eq_true_eq] at hj
    rw [linePatZ_hv_true]
    exact hDH _ hj.2
  · intro t t' ht ht'
    simp only [lineDbl, decide_eq_true_eq] at ht ht'
    rcases hD2 _ ht.2 _ ht'.2 with h | h | h
    · left
      have h' : ((t : ℕ) : ZMod 2049) = ((t' : ℕ) : ZMod 2049) := add_left_cancel h
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      exact h'
    · right; left
      exact lineDbl_two c t' t ht'.1 ht.1 h
    · right; right
      exact lineDbl_two c t t' ht.1 ht'.1 h

/-- The activities along the line, zeroed at `cs`, are bounded by the table through the stage-2 types: doubled sites
(`DS`, `DL`) by `aD`, the other heavy sites (`K`, `MK`, `LS`, `LL`) by `aK`, zeroed sites are `0`, the rest by the
background `bg` (`B`, `BK`, `Bp`). -/
theorem act_le_tyK4D (tb : CertTable TyK4) (aK aD bg : ℚ) (hact0 : ∀ t, 0 ≤ tb.act t)
    (hKt : ∀ t : TyK4, t.1.val = 2 ∨ t.1.val = 7 ∨
      (((11 ≤ t.1.val ∧ t.1.val ≤ 34) ∨ t.1.val = 40 ∨ t.1.val = 41) ∧ 1 ≤ t.2.val ∧ t.2.val ≤ 8) → aK ≤ tb.act t)
    (hDt : ∀ t : TyK4, t.1.val = 6 ∨ t.1.val = 8 → aD ≤ tb.act t)
    (hBt : ∀ t : TyK4, (t.1.val = 0 ∨ t.1.val = 35 ∨ t.1.val = 38) ∧ t.2.val = 0 → bg ≤ tb.act t)
    (H Dset : Finset (ZMod 2049)) (cs : List (ZMod 2049)) (c : ZMod 2049) {act : ZMod 2049 → ℚ}
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ aK) (hdb : ∀ v ∈ Dset, act v ≤ aD) (hbg : ∀ v, v ∉ H → act v ≤ bg)
    (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) :
    ∀ j : ℕ, j < 2048 → zeroAt act cs (c + (j : ZMod 2049)) ≤ tb.act (tyK4D (linePatZ H cs c) (lineDbl Dset c) j) := by
  intro j hj
  set p := linePatZ H cs c with hp
  set D := lineDbl Dset c with hDdef
  by_cases hz : c + (j : ZMod 2049) ∈ cs
  · -- zeroed: activity `0`
    have : zeroAt act cs (c + (j : ZMod 2049)) = 0 := by unfold zeroAt; rw [if_pos hz]
    rw [this]; exact hact0 _
  have hza : zeroAt act cs (c + (j : ZMod 2049)) = act (c + (j : ZMod 2049)) := by unfold zeroAt; rw [if_neg hz]
  rw [hza]
  by_cases hH : c + (j : ZMod 2049) ∈ H
  · -- heavy
    have hv : p.hv j = true := by rw [hp, linePatZ_hv_true]; exact ⟨hH, hz⟩
    rw [tyK4D_hv p D j (by omega) hv]
    by_cases hDj : D j = true
    · have hmem : c + (j : ZMod 2049) ∈ Dset := by
        simp only [hDdef, lineDbl, decide_eq_true_eq] at hDj; exact hDj.2
      refine le_trans (hdb _ hmem) (hDt _ ?_)
      by_cases hL : leftPair p D j = true
      · right; exact (hvTyD_DL_val p D j hL).1
      · left; exact (hvTyD_DS_val p D j hDj (by simpa using hL)).1
    · have hDj' : D j = false := by simpa using hDj
      have hnot : c + (j : ZMod 2049) ∉ Dset := by
        intro hmem
        apply hDj
        simp only [hDdef, lineDbl, decide_eq_true_eq]
        refine ⟨?_, hmem⟩
        by_contra hge
        have hj7 : j = 2047 := by omega
        subst hj7
        exact h7 hH
      refine le_trans (hhv _ hH hnot) (hKt _ ?_)
      by_cases hm : midPair D j = true
      · right; left; exact (hvTyD_MK_val p D j hDj' hm).1
      · have hm' : midPair D j = false := by simpa using hm
        rcases hs : scanD p D 8 (j + 1) with _ | k
        · left; exact (hvTyD_K_val p D j hDj' hm' hs).1
        · by_cases hL : leftPair p D (j + 1 + k) = true
          · obtain ⟨h1, h2⟩ := hvTyD_LL_val p D j k hDj' hm' hs hL
            right; right
            have hk8 := scanD_lt p D 8 (j + 1) k hs
            refine ⟨?_, by rw [h2]; omega⟩
            rw [h1]
            have := eK_le p (j + 1 + k + 2)
            unfold llKind; split_ifs <;> omega
          · obtain ⟨h1, h2⟩ := hvTyD_LS_val p D j k hDj' hm' hs (by simpa using hL)
            right; right
            have hk8 := scanD_lt p D 8 (j + 1) k hs
            refine ⟨?_, by rw [h2]; omega⟩
            rw [h1]
            have := eK_le p (j + 1 + k)
            left; omega
  · -- background
    have hv : p.hv j = false := by rw [hp, linePatZ_hv_false]; exact Or.inl hH
    refine le_trans (hbg _ hH) (hBt _ ?_)
    rcases Nat.lt_or_ge j 2047 with h | h
    · obtain ⟨he, h0 | h1 | h35⟩ := tyK4D_bg_val p D j (by omega) hv
      · exact ⟨Or.inl h0.1, he⟩
      · exfalso
        -- kind `Z` only at zeroed sites
        have hzero : p.zero j = false := by rw [hp, linePatZ_zero]; exact decide_eq_false hz
        have hhit : p.hit j = false := by rw [hp, linePatZ_hit]; exact decide_eq_false hH
        have : (tyK4D p D j).1.val ≠ 1 := by
          unfold tyK4D
          rw [if_neg (by omega), if_neg (by omega), if_neg (by simp [hzero]), if_neg (by simp [hhit])]
          split_ifs <;> simp
        exact this h1
      · exact ⟨Or.inr (Or.inl h35.1), he⟩
    · have hj7 : j = 2047 := by omega
      subst hj7
      have hzero : p.zero 2047 = false := by rw [hp, linePatZ_zero]; exact decide_eq_false hz
      have hhit : p.hit 2047 = false := by rw [hp, linePatZ_hit]; exact decide_eq_false hH
      unfold tyK4D
      rw [if_neg (by omega), if_neg (by omega), if_neg (by simp [hzero]), if_neg (by simp [hhit])]
      by_cases h8 : p.hv (2047 + 1) = true
      · rw [if_pos h8]; exact ⟨Or.inr (Or.inl rfl), rfl⟩
      · rw [if_neg h8, if_pos rfl]; exact ⟨Or.inr (Or.inr rfl), rfl⟩

/-! ### The K4 table facts for the certificate -/

theorem K4s10_act_nonneg : ∀ t : TyK4, 0 ≤ certTblK4s10.act t := by decide +kernel
theorem K4s10_th_nonneg : ∀ t : TyK4, 0 ≤ certTblK4s10.th t := by decide +kernel
theorem K4s16_act_nonneg : ∀ t : TyK4, 0 ≤ certTblK4s16.act t := by decide +kernel
theorem K4s16_th_nonneg : ∀ t : TyK4, 0 ≤ certTblK4s16.th t := by decide +kernel
theorem K4s10_act_cb : certTblK4s10.act cbK4 = 1 := by unfold cbK4; decide +kernel
theorem K4s10_act_vb : certTblK4s10.act vbK4 = 0 := by unfold vbK4; decide +kernel
theorem K4s16_act_cb : certTblK4s16.act cbK4 = 1 := by unfold cbK4; decide +kernel
theorem K4s16_act_vb : certTblK4s16.act vbK4 = 0 := by unfold vbK4; decide +kernel

/-- The `K`-like kinds carry at least the kid activity. -/
theorem K4s10_act_Kt_nat : ∀ (k : Fin 42) (e : Fin 13), k.val = 2 ∨ k.val = 7 ∨ (((11 ≤ k.val ∧ k.val ≤ 34) ∨ k.val = 40 ∨ k.val = 41) ∧ 1 ≤ e.val ∧ e.val ≤ 8) → (132021973 / 25000000 : ℚ) ≤ certTblK4s10.act (k, e) := by
  intro k
  fin_cases k <;> decide +kernel
theorem K4s10_act_Kt : ∀ t : TyK4, t.1.val = 2 ∨ t.1.val = 7 ∨ (((11 ≤ t.1.val ∧ t.1.val ≤ 34) ∨ t.1.val = 40 ∨ t.1.val = 41) ∧ 1 ≤ t.2.val ∧ t.2.val ≤ 8) → (132021973 / 25000000 : ℚ) ≤ certTblK4s10.act t := fun t => K4s10_act_Kt_nat t.1 t.2
/-- The doubled kinds carry at least twice the kid activity. -/
theorem K4s10_act_Dt_nat : ∀ (k : Fin 42) (e : Fin 13), k.val = 6 ∨ k.val = 8 → (2640435429 / 250000000 : ℚ) ≤ certTblK4s10.act (k, e) := by
  decide +kernel
theorem K4s10_act_Dt : ∀ t : TyK4, t.1.val = 6 ∨ t.1.val = 8 → (2640435429 / 250000000 : ℚ) ≤ certTblK4s10.act t := fun t => K4s10_act_Dt_nat t.1 t.2
/-- The background kinds carry at least the background activity. -/
theorem K4s10_act_Bt_nat : ∀ (k : Fin 42) (e : Fin 13), (k.val = 0 ∨ k.val = 35 ∨ k.val = 38) ∧ e.val = 0 → (4031 / 250000000 : ℚ) ≤ certTblK4s10.act (k, e) := by
  decide +kernel
theorem K4s10_act_Bt : ∀ t : TyK4, (t.1.val = 0 ∨ t.1.val = 35 ∨ t.1.val = 38) ∧ t.2.val = 0 → (4031 / 250000000 : ℚ) ≤ certTblK4s10.act t := fun t => K4s10_act_Bt_nat t.1 t.2
theorem K4s16_act_Kt_nat : ∀ (k : Fin 42) (e : Fin 13), k.val = 2 ∨ k.val = 7 ∨ (((11 ≤ k.val ∧ k.val ≤ 34) ∨ k.val = 40 ∨ k.val = 41) ∧ 1 ≤ e.val ∧ e.val ≤ 8) → (22925147 / 5000000 : ℚ) ≤ certTblK4s16.act (k, e) := by
  intro k
  fin_cases k <;> decide +kernel
theorem K4s16_act_Kt : ∀ t : TyK4, t.1.val = 2 ∨ t.1.val = 7 ∨ (((11 ≤ t.1.val ∧ t.1.val ≤ 34) ∨ t.1.val = 40 ∨ t.1.val = 41) ∧ 1 ≤ t.2.val ∧ t.2.val ≤ 8) → (22925147 / 5000000 : ℚ) ≤ certTblK4s16.act t := fun t => K4s16_act_Kt_nat t.1 t.2
theorem K4s16_act_Dt_nat : ∀ (k : Fin 42) (e : Fin 13), k.val = 6 ∨ k.val = 8 → (45850293 / 5000000 : ℚ) ≤ certTblK4s16.act (k, e) := by
  decide +kernel
theorem K4s16_act_Dt : ∀ t : TyK4, t.1.val = 6 ∨ t.1.val = 8 → (45850293 / 5000000 : ℚ) ≤ certTblK4s16.act t := fun t => K4s16_act_Dt_nat t.1 t.2
theorem K4s16_act_Bt_nat : ∀ (k : Fin 42) (e : Fin 13), (k.val = 0 ∨ k.val = 35 ∨ k.val = 38) ∧ e.val = 0 → (1 / 5000000 : ℚ) ≤ certTblK4s16.act (k, e) := by
  decide +kernel
theorem K4s16_act_Bt : ∀ t : TyK4, (t.1.val = 0 ∨ t.1.val = 35 ∨ t.1.val = 38) ∧ t.2.val = 0 → (1 / 5000000 : ℚ) ≤ certTblK4s16.act t := fun t => K4s16_act_Bt_nat t.1 t.2

/-- The stage-2 cut bound at s10 along the line from `c` (heavy set `H`, doubled set `Dset`, nothing zeroed). -/
theorem cutB_le_K4Ds10 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 132021973 / 25000000) (hdb : ∀ v ∈ Dset, act v ≤ 2640435429 / 250000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 4031 / 250000000) (c : ZMod 2049)
    (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H) :
    cutB (8628 / 100000) act c ≤ Pf (fun j => certTblK4s10.f (tyK4D (linePatZ H [] c) (lineDbl Dset c) j)) 2048 0 *
      (1 + act (c - 1) * certTblK4s10.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s10.f cbK4) := by
  have hD : DblOk (linePatZ H [] c) (lineDbl Dset c) :=
    dblOk_line H Dset [] c (fun v hv => ⟨hDH v hv, List.not_mem_nil⟩) hD2
  have hq7 : (linePatZ H [] c).hv 2047 = false := by rw [linePatZ_hv_false]; exact Or.inl h7
  have hq8 : (linePatZ H [] c).hv 2048 = false := by rw [linePatZ_hv_false]; exact Or.inl h8
  have hty := act_le_tyK4D certTblK4s10 _ _ _ K4s10_act_nonneg K4s10_act_Kt K4s10_act_Dt K4s10_act_Bt H Dset [] c hhv hdb hbg h7
  have hza : ∀ v, zeroAt act [] v = act v := by intro v; unfold zeroAt; rw [if_neg List.not_mem_nil]
  simp only [hza] at hty
  exact cutB_le_K4D (by norm_num) (by norm_num) hact c certTblK4s10 K4s10_act_nonneg K4s10_th_nonneg triK4_ok10 okCbK4_10
    (by rw [K4s10_act_cb]) K4s10_act_vb _ _ hD hq7 hq8 hty

/-- The stage-2 forced term at s10: the window site `ck` with the earlier window sites `cs` zeroed, all window sites off the
heavy set, the heavy set `H` with doubled set `Dset`; the line from `ck + 1` has `ck - 1` and `ck` off `H`. -/
theorem forcedB_le_K4Ds10 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 132021973 / 25000000) (hdb : ∀ v ∈ Dset, act v ≤ 2640435429 / 250000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 4031 / 250000000) (cs : List (ZMod 2049)) (hcs : ∀ v ∈ cs, v ∉ H) (ck : ZMod 2049)
    (hck : ck ∉ H) (h7 : ck + 1 + ((2047 : ℕ) : ZMod 2049) ∉ H) :
    forcedB (8628 / 100000) act cs ck ≤ (4031 / 250000000 : ℚ) *
      (certTblK4s10.th (tyK4D (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) 0) *
        (Pf (fun j => certTblK4s10.f (tyK4D (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) j)) 2048 0 * certTblK4s10.f cbK4)) := by
  have hD : DblOk (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) :=
    dblOk_line H Dset cs (ck + 1) (fun v hv => ⟨hDH v hv, fun hc => hcs v hc (hDH v hv)⟩) hD2
  have hq7 : (linePatZ H cs (ck + 1)).hv 2047 = false := by rw [linePatZ_hv_false]; exact Or.inl h7
  have h8 : ck + 1 + ((2048 : ℕ) : ZMod 2049) = ck := by
    have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    have e : ck + 1 + ((2048 : ℕ) : ZMod 2049) = ck + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
    rw [e, this, add_zero]
  have hq8 : (linePatZ H cs (ck + 1)).hv 2048 = false := by rw [linePatZ_hv_false, h8]; exact Or.inl hck
  have hty := act_le_tyK4D certTblK4s10 _ _ _ K4s10_act_nonneg K4s10_act_Kt K4s10_act_Dt K4s10_act_Bt H Dset cs (ck + 1) hhv hdb hbg h7
  have hbg' : zeroAt act cs ck ≤ 4031 / 250000000 := by
    unfold zeroAt
    split_ifs
    · norm_num
    · exact hbg _ hck
  exact forcedB_le_K4D (by norm_num) (by norm_num) hact cs ck certTblK4s10 K4s10_act_nonneg K4s10_th_nonneg triK4_ok10
    okCbK4_10 (by rw [K4s10_act_cb]) K4s10_act_vb _ _ hD hq7 hq8 hty _ hbg'

/-- The stage-2 cut bound at s16 along the line from `c` (heavy set `H`, doubled set `Dset`, nothing zeroed). -/
theorem cutB_le_K4Ds16 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 22925147 / 5000000) (hdb : ∀ v ∈ Dset, act v ≤ 45850293 / 5000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 1 / 5000000) (c : ZMod 2049)
    (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H) :
    cutB (8628 / 100000) act c ≤ Pf (fun j => certTblK4s16.f (tyK4D (linePatZ H [] c) (lineDbl Dset c) j)) 2048 0 *
      (1 + act (c - 1) * certTblK4s16.th (tyK4D (linePatZ H [] c) (lineDbl Dset c) 0) * certTblK4s16.f cbK4) := by
  have hD : DblOk (linePatZ H [] c) (lineDbl Dset c) :=
    dblOk_line H Dset [] c (fun v hv => ⟨hDH v hv, List.not_mem_nil⟩) hD2
  have hq7 : (linePatZ H [] c).hv 2047 = false := by rw [linePatZ_hv_false]; exact Or.inl h7
  have hq8 : (linePatZ H [] c).hv 2048 = false := by rw [linePatZ_hv_false]; exact Or.inl h8
  have hty := act_le_tyK4D certTblK4s16 _ _ _ K4s16_act_nonneg K4s16_act_Kt K4s16_act_Dt K4s16_act_Bt H Dset [] c hhv hdb hbg h7
  have hza : ∀ v, zeroAt act [] v = act v := by intro v; unfold zeroAt; rw [if_neg List.not_mem_nil]
  simp only [hza] at hty
  exact cutB_le_K4D (by norm_num) (by norm_num) hact c certTblK4s16 K4s16_act_nonneg K4s16_th_nonneg triK4_ok16 okCbK4_16
    (by rw [K4s16_act_cb]) K4s16_act_vb _ _ hD hq7 hq8 hty

/-- The stage-2 forced term at s16: the window site `ck` with the earlier window sites `cs` zeroed, all window sites off the
heavy set, the heavy set `H` with doubled set `Dset`; the line from `ck + 1` has `ck - 1` and `ck` off `H`. -/
theorem forcedB_le_K4Ds16 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 22925147 / 5000000) (hdb : ∀ v ∈ Dset, act v ≤ 45850293 / 5000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 1 / 5000000) (cs : List (ZMod 2049)) (hcs : ∀ v ∈ cs, v ∉ H) (ck : ZMod 2049)
    (hck : ck ∉ H) (h7 : ck + 1 + ((2047 : ℕ) : ZMod 2049) ∉ H) :
    forcedB (8628 / 100000) act cs ck ≤ (1 / 5000000 : ℚ) *
      (certTblK4s16.th (tyK4D (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) 0) *
        (Pf (fun j => certTblK4s16.f (tyK4D (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) j)) 2048 0 * certTblK4s16.f cbK4)) := by
  have hD : DblOk (linePatZ H cs (ck + 1)) (lineDbl Dset (ck + 1)) :=
    dblOk_line H Dset cs (ck + 1) (fun v hv => ⟨hDH v hv, fun hc => hcs v hc (hDH v hv)⟩) hD2
  have hq7 : (linePatZ H cs (ck + 1)).hv 2047 = false := by rw [linePatZ_hv_false]; exact Or.inl h7
  have h8 : ck + 1 + ((2048 : ℕ) : ZMod 2049) = ck := by
    have : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
    have e : ck + 1 + ((2048 : ℕ) : ZMod 2049) = ck + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
    rw [e, this, add_zero]
  have hq8 : (linePatZ H cs (ck + 1)).hv 2048 = false := by rw [linePatZ_hv_false, h8]; exact Or.inl hck
  have hty := act_le_tyK4D certTblK4s16 _ _ _ K4s16_act_nonneg K4s16_act_Kt K4s16_act_Dt K4s16_act_Bt H Dset cs (ck + 1) hhv hdb hbg h7
  have hbg' : zeroAt act cs ck ≤ 1 / 5000000 := by
    unfold zeroAt
    split_ifs
    · norm_num
    · exact hbg _ hck
  exact forcedB_le_K4D (by norm_num) (by norm_num) hact cs ck certTblK4s16 K4s16_act_nonneg K4s16_th_nonneg triK4_ok16
    okCbK4_16 (by rw [K4s16_act_cb]) K4s16_act_vb _ _ hD hq7 hq8 hty _ hbg'

#print axioms K4s10_act_Kt
#print axioms cutB_le_K4Ds10
#print axioms forcedB_le_K4Ds10
#print axioms forcedB_le_table
#print axioms cutB_le_K4D
#print axioms forcedB_le_K4D
#print axioms dblOk_line
#print axioms act_le_tyK4D
#print axioms cutB_le_K4Ds16
#print axioms forcedB_le_K4Ds16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
