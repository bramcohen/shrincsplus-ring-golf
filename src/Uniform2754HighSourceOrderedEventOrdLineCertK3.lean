import Uniform2754HighSourceOrderedEventOrdLineTypeK3
import Uniform2754HighSourceOrderedEventOrdCutSmall
import Uniform2754HighSourceOrderedEventOrdFarSite
/-!
Stage 1 of the K3 certificate along a real line: the small cut read from a table (danieljperry-c1).  Additive, new names.
No `sorry`.  No blanket Mathlib import.  Imports OrdLineTypeK3 (stacked on OrdCertTableK3), OrdCutSmall, OrdFarSite.

`cutB_le_table_small` : `cutB_le_cert_small` with a certificate table read through a typing `ty : Nat -> T`: the line
activities bounded by the table (`act (c + j) <= act (ty j)`, `j < 2048`), the cut site of a type with activity at
least `1`, the site clauses `ok3` along the typed line.  `cutB_le_K3` : the K3 version, where the clauses come from the
grammar (`CertTriK3`, by `tyK3_sc`) and the cut clauses (`okCbK3`).  `linePatOf H c` : the stage-1 pattern of a heavy set
`H` (no zeroed site), `act_le_tyK3_linePatOf` : the activity bound through the types from `act <= a_K` on `H` and
`act <= bg` off `H`.  `exists_cut_K3` : a cut with `c + 2047`, `c + 2048`, `c`, `c + 1` off a small heavy set
(`7 card H < 2049`, OrdFarSite).  `cutB_le_K3s10`, `cutB_le_K3s16` : the two tables of OrdCertTableK3, with the
nonnegativity of their entries and the stage-1 activities checked by `decide +kernel`:

  cutB u act c <= Pf (f o tyK3 (linePatOf H c)) 2048 0 * (1 + act (c - 1) * th_B * f_CB).

What remains for the one-date step (stage 3) is the ratio `Xi * Pf (...) * (1 + ...) <= splitE * Phi_s`, with
Amine's OrdKBlockProd for the products over the `K` blocks.  Stage 2 adds the doubled types.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

set_option Elab.async false

/-! ### The small-cut certificate read from a table -/

/-- `cutB_le_cert_small` with the line activities bounded by a table: `act (c + j) <= act (ty j)` for `j < 2048`, the cut
site (activity `1` in the small-cut form) of a type with activity at least `1`, and the site clauses of the table along the
typed line (`j <= 2048`, the last one at the triple `(ty 2048, ty 2049, ty 2050)`).  The front factor carries the type of the
first site and the cut type. -/
theorem cutB_le_table_small {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v)
    (c : ZMod 2049) {T : Type} (tb : CertTable T) (ty : ℕ → T) (hact0 : ∀ t, 0 ≤ tb.act t) (hth0 : ∀ t, 0 ≤ tb.th t)
    (hty : ∀ j : ℕ, j < 2048 → act (c + (j : ZMod 2049)) ≤ tb.act (ty j)) (h48 : 1 ≤ tb.act (ty 2048))
    (h3 : ∀ j : ℕ, j ≤ 2048 → tb.ok3 u (ty j) (ty (j + 1)) (ty (j + 2)))
    (hf49 : 1 ≤ tb.f (ty 2049)) (hth49 : 1 ≤ tb.th (ty 2049)) (hth50 : 1 ≤ tb.th (ty 2050)) :
    cutB u act c ≤ Pf (fun j => tb.f (ty j)) 2048 0 * (1 + act (c - 1) * tb.th (ty 0) * tb.f (ty 2048)) := by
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
  refine cutB_le_cert_small (f := fun j => tb.f (ty j)) (th := fun j => tb.th (ty j)) hu hu1 hact c ?_ ?_ ?_ ?_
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
  · intro j hj
    have hO := (h3 j hj).2.2.1
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hA' j) (hth0 _))) hO
  · intro j hj
    have hE := (h3 j hj).2.2.2
    refine le_trans (add_le_add le_rfl ?_) hE
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (hA' j) hu) (hA' (j + 1)) (hA'0 _) (mul_nonneg hu (hact0 _))) (hth0 _)

/-! ### The K3 table along a typed line -/

/-- The small-cut bound for a K3 table along a line typed by `tyK3` from a quiet-cut pattern: the table passes the grammar
(`hok`, e.g. `triK3_ok10`), the cut clauses (`hcb`, e.g. `okCbK3_10`), has cut activity at least `1` and virtual activity
`0`, and the line activities are bounded by the table through the types. -/
theorem cutB_le_K3 {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (tb : CertTable TyK3) (hact0 : ∀ t, 0 ≤ tb.act t) (hth0 : ∀ t, 0 ≤ tb.th t)
    (hok : ∀ t1 t2 t3, CertTriK3 t1 t2 t3 → tb.ok3 u t1 t2 t3) (hcb : okCbK3 tb) (hcb1 : 1 ≤ tb.act cbK3)
    (hvb : tb.act vbK3 = 0) (p : Pat) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false)
    (hty : ∀ j : ℕ, j < 2048 → act (c + (j : ZMod 2049)) ≤ tb.act (tyK3 p j)) :
    cutB u act c ≤ Pf (fun j => tb.f (tyK3 p j)) 2048 0 * (1 + act (c - 1) * tb.th (tyK3 p 0) * tb.f cbK3) := by
  have h48 : tyK3 p 2048 = cbK3 := by simp [tyK3]
  have h49 : ∀ j, 2049 ≤ j → tyK3 p j = vbK3 := by
    intro j hj
    simp [tyK3, show j ≠ 2048 by omega, hj]
  obtain ⟨hf1, hth1, hf2, hth2, hO, hE⟩ := hcb
  have h3 : ∀ j : ℕ, j ≤ 2048 → tb.ok3 u (tyK3 p j) (tyK3 p (j + 1)) (tyK3 p (j + 2)) := by
    intro j hj
    rcases Nat.lt_or_ge j 2048 with h | h
    · exact hok _ _ _ ⟨tyK3_sc p hq7 hq8 j (by omega), tyK3_sc p hq7 hq8 (j + 1) (by omega)⟩
    · have hj' : j = 2048 := by omega
      subst hj'
      rw [h48, h49 (2048 + 1) (by norm_num), h49 (2048 + 2) (by norm_num)]
      refine ⟨hf1, hth1, hO, ?_⟩
      rw [hvb]
      simpa using hE
  have := cutB_le_table_small hu hu1 hact c tb (tyK3 p) hact0 hth0 hty (by rw [h48]; exact hcb1) h3
    (by rw [h49 2049 le_rfl]; exact hf2) (by rw [h49 2049 le_rfl]; exact hth2) (by rw [h49 2050 (by norm_num)]; exact hth2)
  rwa [h48] at this

/-! ### Stage 1 patterns: a heavy set, nothing zeroed -/

/-- The stage-1 pattern of the line cut at `c`: heavy where the chain value lies in the heavy set `H` (the kid sites of the
current slice and the root kids), nothing zeroed. -/
def linePatOf (H : Finset (ZMod 2049)) (c : ZMod 2049) : Pat :=
  ⟨fun j => decide (c + (j : ZMod 2049) ∈ H), fun _ => false⟩

theorem linePatOf_hv (H : Finset (ZMod 2049)) (c : ZMod 2049) (j : ℕ) :
    (linePatOf H c).hv j = decide (c + (j : ZMod 2049) ∈ H) := by
  simp [Pat.hv, linePatOf]

/-- The activities along the line are bounded by the table through the stage-1 types: heavy sites by the `K` activity, the
other sites by the background activity of `B`, `BK`, `Bp`. -/
theorem act_le_tyK3_linePatOf (tb : CertTable TyK3) (aK bg : ℚ) (hK : ∀ e : Fin 13, aK ≤ tb.act ((2 : Fin 40), e))
    (hB : bg ≤ tb.act ((0 : Fin 40), (0 : Fin 13))) (hBK : bg ≤ tb.act ((35 : Fin 40), (0 : Fin 13)))
    (hBp : bg ≤ tb.act ((38 : Fin 40), (0 : Fin 13))) (H : Finset (ZMod 2049)) (c : ZMod 2049) {act : ZMod 2049 → ℚ}
    (hhv : ∀ v ∈ H, act v ≤ aK) (hbg : ∀ v, v ∉ H → act v ≤ bg) :
    ∀ j : ℕ, j < 2048 → act (c + (j : ZMod 2049)) ≤ tb.act (tyK3 (linePatOf H c) j) := by
  intro j hj
  have hz : (linePatOf H c).zero j = false := rfl
  have hh : (linePatOf H c).hit j = decide (c + (j : ZMod 2049) ∈ H) := rfl
  simp only [tyK3, show j ≠ 2048 by omega, show ¬ 2049 ≤ j by omega, if_false, hz, Bool.false_eq_true, hh]
  by_cases hm : c + (j : ZMod 2049) ∈ H
  · simp only [hm, decide_true, if_true]
    exact le_trans (hhv _ hm) (hK _)
  · simp only [hm, decide_false, Bool.false_eq_true, if_false]
    split_ifs
    · exact le_trans (hbg _ hm) hBK
    · exact le_trans (hbg _ hm) hBp
    · exact le_trans (hbg _ hm) hB

/-- Stage 1 along a real line: a heavy set `H` with activities at most `aK` on `H` and at most `bg` off `H`, a cut `c` with
`c + 2047`, `c + 2048` off `H`, and a K3 table passing the grammar and the cut clauses give the small-cut bound with the
product of `f` over the types. -/
theorem cutB_le_K3_line {u : ℚ} {act : ZMod 2049 → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hact : ∀ v, 0 ≤ act v)
    (tb : CertTable TyK3) (hact0 : ∀ t, 0 ≤ tb.act t) (hth0 : ∀ t, 0 ≤ tb.th t)
    (hok : ∀ t1 t2 t3, CertTriK3 t1 t2 t3 → tb.ok3 u t1 t2 t3) (hcb : okCbK3 tb) (hcb1 : 1 ≤ tb.act cbK3)
    (hvb : tb.act vbK3 = 0) (aK bg : ℚ) (hK : ∀ e : Fin 13, aK ≤ tb.act ((2 : Fin 40), e))
    (hB : bg ≤ tb.act ((0 : Fin 40), (0 : Fin 13))) (hBK : bg ≤ tb.act ((35 : Fin 40), (0 : Fin 13)))
    (hBp : bg ≤ tb.act ((38 : Fin 40), (0 : Fin 13))) (H : Finset (ZMod 2049))
    (hhv : ∀ v ∈ H, act v ≤ aK) (hbg : ∀ v, v ∉ H → act v ≤ bg) (c : ZMod 2049)
    (h7 : c + ((2047 : ℕ) : ZMod 2049) ∉ H) (h8 : c + ((2048 : ℕ) : ZMod 2049) ∉ H) :
    cutB u act c ≤ Pf (fun j => tb.f (tyK3 (linePatOf H c) j)) 2048 0 *
      (1 + act (c - 1) * tb.th (tyK3 (linePatOf H c) 0) * tb.f cbK3) :=
  cutB_le_K3 hu hu1 hact c tb hact0 hth0 hok hcb hcb1 hvb (linePatOf H c)
    (by rw [linePatOf_hv]; exact decide_eq_false h7) (by rw [linePatOf_hv]; exact decide_eq_false h8)
    (act_le_tyK3_linePatOf tb aK bg hK hB hBK hBp H c hhv hbg)

/-- A cut for stage 1 when the heavy set is small (`7 * card H < 2049`, OrdFarSite): the sites `c + 2047`, `c + 2048`
(the site before the cut and the cut itself), `c` and `c + 1` are all off `H`, so the line starts with a plain `B`. -/
theorem exists_cut_K3 (H : Finset (ZMod 2049)) (hH : 7 * H.card < 2049) :
    ∃ c : ZMod 2049, c + ((2047 : ℕ) : ZMod 2049) ∉ H ∧ c + ((2048 : ℕ) : ZMod 2049) ∉ H ∧ c ∉ H ∧ c + 1 ∉ H := by
  obtain ⟨d, hd⟩ := exists_far_site H hH
  have h2049 : ((2049 : ℕ) : ZMod 2049) = 0 := ZMod.natCast_self 2049
  refine ⟨d + 2, ?_, ?_, ?_, ?_⟩
  · have h := hd 3 (by norm_num)
    have e : d + 2 + ((2047 : ℕ) : ZMod 2049) = d + ((3 : ℕ) : ZMod 2049) - 3 := by
      have : d + 2 + ((2047 : ℕ) : ZMod 2049) = d + ((2049 : ℕ) : ZMod 2049) := by push_cast; ring
      rw [this, h2049]; push_cast; ring
    rwa [e]
  · have h := hd 4 (by norm_num)
    have e : d + 2 + ((2048 : ℕ) : ZMod 2049) = d + ((4 : ℕ) : ZMod 2049) - 3 := by
      have : d + 2 + ((2048 : ℕ) : ZMod 2049) = d + ((2049 : ℕ) : ZMod 2049) + 1 := by push_cast; ring
      rw [this, h2049]; push_cast; ring
    rwa [e]
  · have h := hd 5 (by norm_num)
    have e : d + 2 = d + ((5 : ℕ) : ZMod 2049) - 3 := by push_cast; ring
    rwa [e]
  · have h := hd 6 (by norm_num)
    have e : d + 2 + 1 = d + ((6 : ℕ) : ZMod 2049) - 3 := by push_cast; ring
    rwa [e]

/-- The first site of the line of `exists_cut_K3` is a plain `B`: `c`, `c + 1` off `H`. -/
theorem tyK3_linePatOf_zero_eq_B (H : Finset (ZMod 2049)) (c : ZMod 2049) (h0 : c ∉ H) (h1 : c + 1 ∉ H) :
    tyK3 (linePatOf H c) 0 = ((0 : Fin 40), (0 : Fin 13)) := by
  have hz : (linePatOf H c).zero 0 = false := rfl
  have hh : (linePatOf H c).hit 0 = false := by
    show decide (c + ((0 : ℕ) : ZMod 2049) ∈ H) = false
    simp [h0]
  have hv : (linePatOf H c).hv (0 + 1) = false := by
    rw [linePatOf_hv]
    simp [h1]
  simp [tyK3, hz, hh, hv]

/-! ### The two tables of OrdCertTableK3 -/

set_option maxRecDepth 100000 in
theorem K3s10_act_nonneg : ∀ t : TyK3, 0 ≤ certTblK3s10.act t := by decide +kernel
set_option maxRecDepth 100000 in
theorem K3s10_th_nonneg : ∀ t : TyK3, 0 ≤ certTblK3s10.th t := by decide +kernel
set_option maxRecDepth 100000 in
theorem K3s16_act_nonneg : ∀ t : TyK3, 0 ≤ certTblK3s16.act t := by decide +kernel
set_option maxRecDepth 100000 in
theorem K3s16_th_nonneg : ∀ t : TyK3, 0 ≤ certTblK3s16.th t := by decide +kernel

theorem K3s10_act_cb : certTblK3s10.act cbK3 = 1 := by unfold cbK3; decide +kernel
theorem K3s10_act_vb : certTblK3s10.act vbK3 = 0 := by unfold vbK3; decide +kernel
theorem K3s16_act_cb : certTblK3s16.act cbK3 = 1 := by unfold cbK3; decide +kernel
theorem K3s16_act_vb : certTblK3s16.act vbK3 = 0 := by unfold vbK3; decide +kernel

/-- The s10 activities of the stage-1 kinds: `K` (every depth) is `132021973 / 25000000`, `B`, `BK`, `Bp` are
`4031 / 250000000`. -/
theorem K3s10_act_K : ∀ e : Fin 13, (132021973 / 25000000 : ℚ) ≤ certTblK3s10.act ((2 : Fin 40), e) := by decide +kernel
theorem K3s10_act_B : (4031 / 250000000 : ℚ) ≤ certTblK3s10.act ((0 : Fin 40), (0 : Fin 13)) ∧
    (4031 / 250000000 : ℚ) ≤ certTblK3s10.act ((35 : Fin 40), (0 : Fin 13)) ∧
    (4031 / 250000000 : ℚ) ≤ certTblK3s10.act ((38 : Fin 40), (0 : Fin 13)) := by decide +kernel
theorem K3s16_act_K : ∀ e : Fin 13, (22925147 / 5000000 : ℚ) ≤ certTblK3s16.act ((2 : Fin 40), e) := by decide +kernel
theorem K3s16_act_B : (1 / 5000000 : ℚ) ≤ certTblK3s16.act ((0 : Fin 40), (0 : Fin 13)) ∧
    (1 / 5000000 : ℚ) ≤ certTblK3s16.act ((35 : Fin 40), (0 : Fin 13)) ∧
    (1 / 5000000 : ℚ) ≤ certTblK3s16.act ((38 : Fin 40), (0 : Fin 13)) := by decide +kernel

/-- Stage 1 with the s10 table: heavy activities at most `a_K = 132021973 / 25000000` (`kappa_11 + 1.6124e-5`), background
at most `4031 / 250000000`, a small heavy set.  The bound on `cutB` at the far cut with `Pf` over the types and the front
factor `1 + act (c - 1) * th_B * f_CB`. -/
theorem cutB_le_K3s10 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H : Finset (ZMod 2049)) (hH : 7 * H.card < 2049)
    (hhv : ∀ v ∈ H, act v ≤ 132021973 / 25000000) (hbg : ∀ v, v ∉ H → act v ≤ 4031 / 250000000) :
    ∃ c : ZMod 2049, c ∉ H ∧ c + ((2047 : ℕ) : ZMod 2049) ∉ H ∧ c + ((2048 : ℕ) : ZMod 2049) ∉ H ∧
      cutB (8628 / 100000) act c ≤ Pf (fun j => certTblK3s10.f (tyK3 (linePatOf H c) j)) 2048 0 *
        (1 + act (c - 1) * certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) * certTblK3s10.f cbK3) := by
  obtain ⟨c, h7, h8, h0, h1⟩ := exists_cut_K3 H hH
  refine ⟨c, h0, h7, h8, ?_⟩
  have := cutB_le_K3_line (by norm_num) (by norm_num) hact certTblK3s10 K3s10_act_nonneg K3s10_th_nonneg triK3_ok10
    okCbK3_10 (by rw [K3s10_act_cb]) K3s10_act_vb _ _ K3s10_act_K K3s10_act_B.1 K3s10_act_B.2.1 K3s10_act_B.2.2 H hhv hbg c h7 h8
  rwa [tyK3_linePatOf_zero_eq_B H c h0 h1] at this

/-- Stage 1 with the s16 table. -/
theorem cutB_le_K3s16 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H : Finset (ZMod 2049)) (hH : 7 * H.card < 2049)
    (hhv : ∀ v ∈ H, act v ≤ 22925147 / 5000000) (hbg : ∀ v, v ∉ H → act v ≤ 1 / 5000000) :
    ∃ c : ZMod 2049, c ∉ H ∧ c + ((2047 : ℕ) : ZMod 2049) ∉ H ∧ c + ((2048 : ℕ) : ZMod 2049) ∉ H ∧
      cutB (8628 / 100000) act c ≤ Pf (fun j => certTblK3s16.f (tyK3 (linePatOf H c) j)) 2048 0 *
        (1 + act (c - 1) * certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) * certTblK3s16.f cbK3) := by
  obtain ⟨c, h7, h8, h0, h1⟩ := exists_cut_K3 H hH
  refine ⟨c, h0, h7, h8, ?_⟩
  have := cutB_le_K3_line (by norm_num) (by norm_num) hact certTblK3s16 K3s16_act_nonneg K3s16_th_nonneg triK3_ok16
    okCbK3_16 (by rw [K3s16_act_cb]) K3s16_act_vb _ _ K3s16_act_K K3s16_act_B.1 K3s16_act_B.2.1 K3s16_act_B.2.2 H hhv hbg c h7 h8
  rwa [tyK3_linePatOf_zero_eq_B H c h0 h1] at this

#print axioms cutB_le_table_small
#print axioms cutB_le_K3
#print axioms cutB_le_K3_line
#print axioms exists_cut_K3
#print axioms cutB_le_K3s10
#print axioms cutB_le_K3s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
