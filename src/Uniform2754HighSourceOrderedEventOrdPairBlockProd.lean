import Uniform2754HighSourceOrderedEventOrdDoubledBlockProd
/-!
Doubled PAIR stretches of the K4 table against `kappa_s` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdDoubledBlockProd only (stacked: needs OrdCertTableK4 and OrdDoubledBlockProd built first).
A stretch of `L` heavy sites (depths `L-1, ..., 0`) with two doubled sites at depths `d` and `d+2` (a K site between), `L >= d + 3`.
Type at depth `e`: K(min e 12) for `e < d`; DS(min d 12) at `d`; MK(min d 12) at `d+1`; DL(min d 12) at `d+2`;
LL_(min d 12)(e - d - 2) for `1 <= e - d - 2 <= 8`; K(min e 12) above.  `pairProd tb d L` is the product of `f`.
`pairProd_le10/16`: `pairProd <= 13.48 * kappa_s^(L-2)` (s10), `10.83 * kappa_s^(L-2)` (s16), i.e. at most 0.374 / 0.301 of `36 * kappa_s^(L-2)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def kK (e : ℕ) : TyK4 := ((2 : Fin 42), ⟨min e 12, by omega⟩)
def tDS (d : ℕ) : TyK4 := ((6 : Fin 42), ⟨min d 12, by omega⟩)
def tMK (d : ℕ) : TyK4 := ((7 : Fin 42), ⟨min d 12, by omega⟩)
def tDL (d : ℕ) : TyK4 := ((8 : Fin 42), ⟨min d 12, by omega⟩)
def tLL (d j : ℕ) : TyK4 :=
  (⟨(if min d 12 ≤ 10 then 24 + min d 12 else 29 + min d 12) % 42, Nat.mod_lt _ (by omega)⟩, ⟨min j 12, by omega⟩)

theorem kK_eq (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) : kK a = kK b := by
  unfold kK
  have h : min a 12 = min b 12 := by omega
  simp only [h]

theorem tDS_eq (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) : tDS a = tDS b := by
  unfold tDS
  have h : min a 12 = min b 12 := by omega
  simp only [h]

theorem tMK_eq (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) : tMK a = tMK b := by
  unfold tMK
  have h : min a 12 = min b 12 := by omega
  simp only [h]

theorem tDL_eq (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) : tDL a = tDL b := by
  unfold tDL
  have h : min a 12 = min b 12 := by omega
  simp only [h]

theorem tLL_eq (a b j : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) : tLL a j = tLL b j := by
  unfold tLL
  have h : min a 12 = min b 12 := by omega
  simp only [h]

/-- The type at depth `e` of a stretch with doubled sites at depths `d` and `d + 2`. -/
def pTy (d e : ℕ) : TyK4 :=
  if e < d then kK e
  else if e = d then tDS d
  else if e = d + 1 then tMK d
  else if e = d + 2 then tDL d
  else if e - (d + 2) ≤ 8 then tLL d (e - (d + 2))
  else kK e

def fAtP (tb : CertTable TyK4) (d e : ℕ) : ℚ := tb.f (pTy d e)

def pairProd (tb : CertTable TyK4) (d L : ℕ) : ℚ := ((List.range L).map (fAtP tb d)).prod

theorem pairProd_succ (tb : CertTable TyK4) (d L : ℕ) : pairProd tb d (L + 1) = pairProd tb d L * fAtP tb d L := by
  unfold pairProd
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

theorem pairProd_nonneg (tb : CertTable TyK4) (hf : ∀ t, 1 ≤ tb.f t) (d L : ℕ) : 0 ≤ pairProd tb d L := by
  induction L with
  | zero => simp [pairProd]
  | succ n ih =>
    rw [pairProd_succ]
    exact mul_nonneg ih (le_trans zero_le_one (hf _))

/-- Far above the pair every site is a deep K column. -/
theorem fAtP_deep (tb : CertTable TyK4) (d e : ℕ) (h : d + 12 ≤ e) :
    fAtP tb d e = tb.f (kK 12) := by
  unfold fAtP pTy
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [kK_eq e 12 (by omega) le_rfl]

/-- The pair stretch splits: plain K block on the right, then DS, MK, DL, then the left part. -/
theorem pairProd_split (tb : CertTable TyK4) (d m : ℕ) :
    pairProd tb d (d + 3 + m) = blockProdD tb d *
      (fAtP tb d d * fAtP tb d (d + 1) * fAtP tb d (d + 1 + 1) * ((List.range m).map (fun j => fAtP tb d (d + 3 + j))).prod) := by
  have hR : ((List.range d).map (fAtP tb d)).prod = blockProdD tb d := by
    unfold blockProdD
    congr 1
    apply List.map_congr_left
    intro e he
    have h1 : e < d := List.mem_range.1 he
    unfold fAtP pTy fKdD
    rw [if_pos h1]
    rfl
  unfold pairProd
  rw [List.range_add, List.map_append, List.prod_append]
  simp only [show d + 3 = d + 1 + 1 + 1 from rfl, List.range_succ, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, hR, List.map_map, Function.comp_def]
  simp [mul_assoc, add_assoc]

/-- The pair part does not depend on `d` once `d >= 12`. -/
theorem pair_shift (tb : CertTable TyK4) (d m : ℕ) (hd : 12 ≤ d) :
    fAtP tb d d * fAtP tb d (d + 1) * fAtP tb d (d + 1 + 1) * ((List.range m).map (fun j => fAtP tb d (d + 3 + j))).prod =
      fAtP tb 12 12 * fAtP tb 12 (12 + 1) * fAtP tb 12 (12 + 1 + 1) * ((List.range m).map (fun j => fAtP tb 12 (12 + 3 + j))).prod := by
  have h0 : fAtP tb d d = fAtP tb 12 12 := by
    unfold fAtP pTy
    rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl, tDS_eq d 12 hd le_rfl]
  have h1 : fAtP tb d (d + 1) = fAtP tb 12 (12 + 1) := by
    unfold fAtP pTy
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl, tMK_eq d 12 hd le_rfl]
  have h2 : fAtP tb d (d + 1 + 1) = fAtP tb 12 (12 + 1 + 1) := by
    unfold fAtP pTy
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega), tDL_eq d 12 hd le_rfl]
  have hj : ∀ j ∈ List.range m, fAtP tb d (d + 3 + j) = fAtP tb 12 (12 + 3 + j) := by
    intro j _
    unfold fAtP pTy
    by_cases hj8 : j + 1 ≤ 8
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [tLL_eq d 12 _ hd le_rfl]
      have : d + 3 + j - (d + 2) = 12 + 3 + j - (12 + 2) := by omega
      rw [this]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [kK_eq (d + 3 + j) (12 + 3 + j) (by omega) (by omega)]
  rw [h0, h1, h2, List.map_congr_left hj]

/-- Deep extension: every extra deep site multiplies by at most `kappa`. -/
theorem pairProd_deep (tb : CertTable TyK4) (hf : ∀ t, 1 ≤ tb.f t) (kap : ℚ)
    (h12 : tb.f (kK 12) ≤ kap) (d n : ℕ) :
    pairProd tb d (d + 12 + n) ≤ pairProd tb d (d + 12) * kap ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk0 : (0 : ℚ) ≤ tb.f (kK 12) := le_trans zero_le_one (hf _)
    have hkap : (0 : ℚ) ≤ kap := le_trans hk0 h12
    have hP0 := pairProd_nonneg tb hf d (d + 12)
    rw [show d + 12 + (n + 1) = (d + 12 + n) + 1 by omega, pairProd_succ, fAtP_deep tb d (d + 12 + n) (by omega)]
    calc pairProd tb d (d + 12 + n) * tb.f (kK 12)
        ≤ (pairProd tb d (d + 12) * kap ^ n) * kap := mul_le_mul ih h12 hk0 (mul_nonneg hP0 (pow_nonneg hkap n))
      _ = pairProd tb d (d + 12) * kap ^ (n + 1) := by ring

theorem h12P_K4s10 : certTblK4s10.f (kK 12) ≤ kapD10 := h12_K4s10

/-- The finite part: `d <= 11` and the left part of length at most 11. -/
theorem pFin10 : ∀ d : Fin 12, ∀ m : Fin 12,
    pairProd certTblK4s10 d.val (d.val + 3 + m.val) ≤ (337 / 25 : ℚ) * kapD10 ^ (d.val + m.val + 1) := by
  decide +kernel

/-- The pair part for `d >= 12` (all `d` alike), left part of length at most 11, against the plain block bound. -/
theorem pFinZ10 : ∀ m : Fin 12,
    (347 / 100 : ℚ) * (fAtP certTblK4s10 12 12 * fAtP certTblK4s10 12 (12 + 1) * fAtP certTblK4s10 12 (12 + 1 + 1) *
      ((List.range m.val).map (fun j => fAtP certTblK4s10 12 (12 + 3 + j))).prod) ≤
      (337 / 25 : ℚ) * kapD10 ^ (m.val + 3) := by
  decide +kernel

theorem pairProd_fin10 (d m : ℕ) (hm : m ≤ 11) :
    pairProd certTblK4s10 d (d + 3 + m) ≤ (337 / 25 : ℚ) * kapD10 ^ (d + m + 1) := by
  by_cases hd : d ≤ 11
  · exact pFin10 ⟨d, by omega⟩ ⟨m, by omega⟩
  · have h12 : 12 ≤ d := by omega
    rw [pairProd_split, pair_shift _ d m h12]
    have hB := blockProdD_le10 d (by omega)
    have hZ := pFinZ10 ⟨m, by omega⟩
    have hkap : (0 : ℚ) < kapD10 := by unfold kapD10; norm_num
    have hZ0 : (0 : ℚ) ≤ fAtP certTblK4s10 12 12 * fAtP certTblK4s10 12 (12 + 1) * fAtP certTblK4s10 12 (12 + 1 + 1) *
        ((List.range m).map (fun j => fAtP certTblK4s10 12 (12 + 3 + j))).prod := by
      have hp : ∀ x ∈ (List.range m).map (fun j => fAtP certTblK4s10 12 (12 + 3 + j)), (0 : ℚ) ≤ x := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        exact le_trans zero_le_one (hf1_K4s10 _)
      have h1 : (0 : ℚ) ≤ fAtP certTblK4s10 12 12 := le_trans zero_le_one (hf1_K4s10 _)
      have h2 : (0 : ℚ) ≤ fAtP certTblK4s10 12 (12 + 1) := le_trans zero_le_one (hf1_K4s10 _)
      have h3 : (0 : ℚ) ≤ fAtP certTblK4s10 12 (12 + 1 + 1) := le_trans zero_le_one (hf1_K4s10 _)
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (List.prod_nonneg hp)
    calc blockProdD certTblK4s10 d * (fAtP certTblK4s10 12 12 * fAtP certTblK4s10 12 (12 + 1) * fAtP certTblK4s10 12 (12 + 1 + 1) *
          ((List.range m).map (fun j => fAtP certTblK4s10 12 (12 + 3 + j))).prod)
        ≤ ((347 / 100 : ℚ) * kapD10 ^ (d - 2)) * (fAtP certTblK4s10 12 12 * fAtP certTblK4s10 12 (12 + 1) * fAtP certTblK4s10 12 (12 + 1 + 1) *
          ((List.range m).map (fun j => fAtP certTblK4s10 12 (12 + 3 + j))).prod) :=
          mul_le_mul_of_nonneg_right hB hZ0
      _ = kapD10 ^ (d - 2) * ((347 / 100 : ℚ) * (fAtP certTblK4s10 12 12 * fAtP certTblK4s10 12 (12 + 1) * fAtP certTblK4s10 12 (12 + 1 + 1) *
          ((List.range m).map (fun j => fAtP certTblK4s10 12 (12 + 3 + j))).prod)) := by ring
      _ ≤ kapD10 ^ (d - 2) * ((337 / 25 : ℚ) * kapD10 ^ (m + 3)) := mul_le_mul_of_nonneg_left hZ (pow_nonneg hkap.le _)
      _ = (337 / 25 : ℚ) * kapD10 ^ (d + m + 1) := by
          have e : kapD10 ^ (d + m + 1) = kapD10 ^ (d - 2) * kapD10 ^ (m + 3) := by
            rw [← pow_add]; congr 1; omega
          rw [e]; ring

/-- Two doubled sites at depths `d` and `d + 2` (s10): `f`-product at most `13.48 * kappa_s^(L-2)`. -/
theorem pairProd_le10 (d L : ℕ) (hL : d + 3 ≤ L) :
    pairProd certTblK4s10 d L ≤ (337 / 25 : ℚ) * kapD10 ^ (L - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = d + 3 + m := ⟨L - d - 3, by omega⟩
  have hkap : (0 : ℚ) < kapD10 := by unfold kapD10; norm_num
  by_cases hm : m ≤ 11
  · have := pairProd_fin10 d m hm
    rwa [show d + 3 + m - 2 = d + m + 1 by omega]
  · obtain ⟨n, rfl⟩ : ∃ n, m = 9 + n := ⟨m - 9, by omega⟩
    have h0 := pairProd_fin10 d 9 (by omega)
    have h1 := pairProd_deep certTblK4s10 hf1_K4s10 kapD10 h12P_K4s10 d n
    rw [show d + 3 + (9 + n) = d + 12 + n by omega]
    calc pairProd certTblK4s10 d (d + 12 + n) ≤ pairProd certTblK4s10 d (d + 12) * kapD10 ^ n := h1
      _ ≤ ((337 / 25 : ℚ) * kapD10 ^ (d + 9 + 1)) * kapD10 ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hkap.le n)
          have e : d + 3 + 9 = d + 12 := by omega
          rw [e] at h0
          exact h0
      _ = (337 / 25 : ℚ) * kapD10 ^ (d + 12 + n - 2) := by
          rw [show d + 12 + n - 2 = (d + 9 + 1) + n by omega, pow_add]; ring

theorem h12P_K4s16 : certTblK4s16.f (kK 12) ≤ kapD16 := h12_K4s16

/-- The finite part: `d <= 11` and the left part of length at most 11. -/
theorem pFin16 : ∀ d : Fin 12, ∀ m : Fin 12,
    pairProd certTblK4s16 d.val (d.val + 3 + m.val) ≤ (1083 / 100 : ℚ) * kapD16 ^ (d.val + m.val + 1) := by
  decide +kernel

/-- The pair part for `d >= 12` (all `d` alike), left part of length at most 11, against the plain block bound. -/
theorem pFinZ16 : ∀ m : Fin 12,
    (141 / 50 : ℚ) * (fAtP certTblK4s16 12 12 * fAtP certTblK4s16 12 (12 + 1) * fAtP certTblK4s16 12 (12 + 1 + 1) *
      ((List.range m.val).map (fun j => fAtP certTblK4s16 12 (12 + 3 + j))).prod) ≤
      (1083 / 100 : ℚ) * kapD16 ^ (m.val + 3) := by
  decide +kernel

theorem pairProd_fin16 (d m : ℕ) (hm : m ≤ 11) :
    pairProd certTblK4s16 d (d + 3 + m) ≤ (1083 / 100 : ℚ) * kapD16 ^ (d + m + 1) := by
  by_cases hd : d ≤ 11
  · exact pFin16 ⟨d, by omega⟩ ⟨m, by omega⟩
  · have h12 : 12 ≤ d := by omega
    rw [pairProd_split, pair_shift _ d m h12]
    have hB := blockProdD_le16 d (by omega)
    have hZ := pFinZ16 ⟨m, by omega⟩
    have hkap : (0 : ℚ) < kapD16 := by unfold kapD16; norm_num
    have hZ0 : (0 : ℚ) ≤ fAtP certTblK4s16 12 12 * fAtP certTblK4s16 12 (12 + 1) * fAtP certTblK4s16 12 (12 + 1 + 1) *
        ((List.range m).map (fun j => fAtP certTblK4s16 12 (12 + 3 + j))).prod := by
      have hp : ∀ x ∈ (List.range m).map (fun j => fAtP certTblK4s16 12 (12 + 3 + j)), (0 : ℚ) ≤ x := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        exact le_trans zero_le_one (hf1_K4s16 _)
      have h1 : (0 : ℚ) ≤ fAtP certTblK4s16 12 12 := le_trans zero_le_one (hf1_K4s16 _)
      have h2 : (0 : ℚ) ≤ fAtP certTblK4s16 12 (12 + 1) := le_trans zero_le_one (hf1_K4s16 _)
      have h3 : (0 : ℚ) ≤ fAtP certTblK4s16 12 (12 + 1 + 1) := le_trans zero_le_one (hf1_K4s16 _)
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (List.prod_nonneg hp)
    calc blockProdD certTblK4s16 d * (fAtP certTblK4s16 12 12 * fAtP certTblK4s16 12 (12 + 1) * fAtP certTblK4s16 12 (12 + 1 + 1) *
          ((List.range m).map (fun j => fAtP certTblK4s16 12 (12 + 3 + j))).prod)
        ≤ ((141 / 50 : ℚ) * kapD16 ^ (d - 2)) * (fAtP certTblK4s16 12 12 * fAtP certTblK4s16 12 (12 + 1) * fAtP certTblK4s16 12 (12 + 1 + 1) *
          ((List.range m).map (fun j => fAtP certTblK4s16 12 (12 + 3 + j))).prod) :=
          mul_le_mul_of_nonneg_right hB hZ0
      _ = kapD16 ^ (d - 2) * ((141 / 50 : ℚ) * (fAtP certTblK4s16 12 12 * fAtP certTblK4s16 12 (12 + 1) * fAtP certTblK4s16 12 (12 + 1 + 1) *
          ((List.range m).map (fun j => fAtP certTblK4s16 12 (12 + 3 + j))).prod)) := by ring
      _ ≤ kapD16 ^ (d - 2) * ((1083 / 100 : ℚ) * kapD16 ^ (m + 3)) := mul_le_mul_of_nonneg_left hZ (pow_nonneg hkap.le _)
      _ = (1083 / 100 : ℚ) * kapD16 ^ (d + m + 1) := by
          have e : kapD16 ^ (d + m + 1) = kapD16 ^ (d - 2) * kapD16 ^ (m + 3) := by
            rw [← pow_add]; congr 1; omega
          rw [e]; ring

/-- Two doubled sites at depths `d` and `d + 2` (s16): `f`-product at most `10.83 * kappa_s^(L-2)`. -/
theorem pairProd_le16 (d L : ℕ) (hL : d + 3 ≤ L) :
    pairProd certTblK4s16 d L ≤ (1083 / 100 : ℚ) * kapD16 ^ (L - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = d + 3 + m := ⟨L - d - 3, by omega⟩
  have hkap : (0 : ℚ) < kapD16 := by unfold kapD16; norm_num
  by_cases hm : m ≤ 11
  · have := pairProd_fin16 d m hm
    rwa [show d + 3 + m - 2 = d + m + 1 by omega]
  · obtain ⟨n, rfl⟩ : ∃ n, m = 9 + n := ⟨m - 9, by omega⟩
    have h0 := pairProd_fin16 d 9 (by omega)
    have h1 := pairProd_deep certTblK4s16 hf1_K4s16 kapD16 h12P_K4s16 d n
    rw [show d + 3 + (9 + n) = d + 12 + n by omega]
    calc pairProd certTblK4s16 d (d + 12 + n) ≤ pairProd certTblK4s16 d (d + 12) * kapD16 ^ n := h1
      _ ≤ ((1083 / 100 : ℚ) * kapD16 ^ (d + 9 + 1)) * kapD16 ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hkap.le n)
          have e : d + 3 + 9 = d + 12 := by omega
          rw [e] at h0
          exact h0
      _ = (1083 / 100 : ℚ) * kapD16 ^ (d + 12 + n - 2) := by
          rw [show d + 12 + n - 2 = (d + 9 + 1) + n by omega, pow_add]; ring

#print axioms kK_eq
#print axioms tDS_eq
#print axioms tMK_eq
#print axioms tDL_eq
#print axioms tLL_eq
#print axioms pairProd_succ
#print axioms pairProd_nonneg
#print axioms fAtP_deep
#print axioms pairProd_split
#print axioms pair_shift
#print axioms pairProd_deep
#print axioms h12P_K4s10
#print axioms pFin10
#print axioms pFinZ10
#print axioms pairProd_fin10
#print axioms pairProd_le10
#print axioms h12P_K4s16
#print axioms pFin16
#print axioms pFinZ16
#print axioms pairProd_fin16
#print axioms pairProd_le16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
