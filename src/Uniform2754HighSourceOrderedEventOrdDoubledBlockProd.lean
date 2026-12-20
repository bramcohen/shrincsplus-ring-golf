import Uniform2754HighSourceOrderedEventOrdCertTableK4
/-!
Doubled-site stretches of the K4 table against `kappa_s` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdCertTableK4 only.  PART 1 is OrdKBlockProd with K3 replaced by K4 (names `kapD10/16`, `fKdD`, `blockProdD`, `fKD_ratio_*`).
PART 2: a K stretch of `L` heavy sites (depths `L-1, ..., 0`) with ONE doubled site at depth `d < L`: the type at depth `e` is
`dTyD d e` = K(min e 12) for `e < d`; DS(min d 12) at `e = d`; LS_(min d 12)(e - d) for `1 <= e - d <= 8`; K(min e 12) above.
`dBlockProd tb d L` is the product of `f` over the stretch.  `dBlockProd_le10/16`: for `d < L`, `2 <= L`,
`dBlockProd L <= 6.85 * kappa_s^(L-2)` (s10), `5.52 * kappa_s^(L-2)` (s16).  Against `Phi_s = 36 * kappa_s^(L-2)`: at most `0.19` (s10), `0.153` (s16).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def kapD10 : ℚ := 5394903106 / 1000000000
def kapD16 : ℚ := 4702557612 / 1000000000

/-- The `f` of the K column of depth `min d 12`. -/
def fKdD (tb : CertTable TyK4) (d : ℕ) : ℚ := tb.f ((2 : Fin 42), ⟨min d 12, by omega⟩)

/-- The certificate product over a K block of `L` kid sites (depths `L-1, ..., 0`, capped at 12). -/
def blockProdD (tb : CertTable TyK4) (L : ℕ) : ℚ := ((List.range L).map (fKdD tb)).prod

theorem blockProdD_succ (tb : CertTable TyK4) (L : ℕ) :
    blockProdD tb (L + 1) = blockProdD tb L * fKdD tb L := by
  unfold blockProdD
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

theorem fKdD_of_le (tb : CertTable TyK4) (d : ℕ) (h : 12 ≤ d) : fKdD tb d = tb.f ((2 : Fin 42), ⟨12, by omega⟩) := by
  unfold fKdD
  have h2 : (⟨min d 12, by omega⟩ : Fin 13) = ⟨12, by omega⟩ := Fin.ext (by show min d 12 = 12; omega)
  rw [h2]

/-- Every K column has `f <= kappa_s (1 + delta)` (s10). -/
theorem fKD_ratio_le10 : ∀ e : Fin 13, certTblK4s10.f ((2 : Fin 42), e) ≤ kapD10 * (1 + (83 / 10000 : ℚ)) := by decide +kernel
/-- The same at s16. -/
theorem fKD_ratio_le16 : ∀ e : Fin 13, certTblK4s16.f ((2 : Fin 42), e) ≤ kapD16 * (1 + (7 / 1250 : ℚ)) := by decide +kernel
/-- From depth 4 on, `f <= kappa_s (1 - tau)` (s10). -/
theorem fKD_ratio_tail10 : ∀ e : Fin 13, 4 ≤ e.val → certTblK4s10.f ((2 : Fin 42), e) ≤ kapD10 * (1 - (3 / 5000 : ℚ)) := by decide +kernel
/-- The same at s16. -/
theorem fKD_ratio_tail16 : ∀ e : Fin 13, 4 ≤ e.val → certTblK4s16.f ((2 : Fin 42), e) ≤ kapD16 * (1 - (1 / 1250 : ℚ)) := by decide +kernel

theorem blockProdD_small10 : ∀ L : Fin 12, 2 ≤ L.val → blockProdD certTblK4s10 L.val ≤ (347 / 100 : ℚ) * kapD10 ^ (L.val - 2) := by
  decide +kernel
theorem blockProdD_small16 : ∀ L : Fin 12, 2 ≤ L.val → blockProdD certTblK4s16 L.val ≤ (141 / 50 : ℚ) * kapD16 ^ (L.val - 2) := by
  decide +kernel
theorem blockProdD_base10 : blockProdD certTblK4s10 12 ≤ (347 / 100 : ℚ) * kapD10 ^ 10 := by decide +kernel
theorem blockProdD_base16 : blockProdD certTblK4s16 12 ≤ (141 / 50 : ℚ) * kapD16 ^ 10 := by decide +kernel

theorem blockProdD_ge10 (n : ℕ) : blockProdD certTblK4s10 (12 + n) ≤ (347 / 100 : ℚ) * kapD10 ^ (10 + n) := by
  induction n with
  | zero => simpa using blockProdD_base10
  | succ n ih =>
    have h12 : certTblK4s10.f ((2 : Fin 42), ⟨12, by omega⟩) ≤ kapD10 := by
      have := fKD_ratio_tail10 ⟨12, by omega⟩ (by show 4 ≤ 12; omega)
      have hk : (0 : ℚ) < kapD10 := by unfold kapD10; norm_num
      nlinarith
    have hf0 : (0 : ℚ) ≤ certTblK4s10.f ((2 : Fin 42), ⟨12, by omega⟩) := by
      have : (1 : ℚ) ≤ certTblK4s10.f ((2 : Fin 42), ⟨12, by omega⟩) := by decide +kernel
      linarith
    have hk0 : (0 : ℚ) ≤ (347 / 100 : ℚ) * kapD10 ^ (10 + n) := by unfold kapD10; positivity
    have hd : fKdD certTblK4s10 (12 + n) = certTblK4s10.f ((2 : Fin 42), ⟨12, by omega⟩) := fKdD_of_le _ _ (by omega)
    rw [show 12 + (n + 1) = (12 + n) + 1 by omega, blockProdD_succ, hd]
    calc blockProdD certTblK4s10 (12 + n) * certTblK4s10.f ((2 : Fin 42), ⟨12, by omega⟩)
        ≤ ((347 / 100 : ℚ) * kapD10 ^ (10 + n)) * kapD10 := mul_le_mul ih h12 hf0 hk0
      _ = (347 / 100 : ℚ) * kapD10 ^ (10 + (n + 1)) := by ring

theorem blockProdD_ge16 (n : ℕ) : blockProdD certTblK4s16 (12 + n) ≤ (141 / 50 : ℚ) * kapD16 ^ (10 + n) := by
  induction n with
  | zero => simpa using blockProdD_base16
  | succ n ih =>
    have h12 : certTblK4s16.f ((2 : Fin 42), ⟨12, by omega⟩) ≤ kapD16 := by
      have := fKD_ratio_tail16 ⟨12, by omega⟩ (by show 4 ≤ 12; omega)
      have hk : (0 : ℚ) < kapD16 := by unfold kapD16; norm_num
      nlinarith
    have hf0 : (0 : ℚ) ≤ certTblK4s16.f ((2 : Fin 42), ⟨12, by omega⟩) := by
      have : (1 : ℚ) ≤ certTblK4s16.f ((2 : Fin 42), ⟨12, by omega⟩) := by decide +kernel
      linarith
    have hk0 : (0 : ℚ) ≤ (141 / 50 : ℚ) * kapD16 ^ (10 + n) := by unfold kapD16; positivity
    have hd : fKdD certTblK4s16 (12 + n) = certTblK4s16.f ((2 : Fin 42), ⟨12, by omega⟩) := fKdD_of_le _ _ (by omega)
    rw [show 12 + (n + 1) = (12 + n) + 1 by omega, blockProdD_succ, hd]
    calc blockProdD certTblK4s16 (12 + n) * certTblK4s16.f ((2 : Fin 42), ⟨12, by omega⟩)
        ≤ ((141 / 50 : ℚ) * kapD16 ^ (10 + n)) * kapD16 := mul_le_mul ih h12 hf0 hk0
      _ = (141 / 50 : ℚ) * kapD16 ^ (10 + (n + 1)) := by ring

/-- The K block product at s10: `<= M * kappa_s^(L-2)` for every block of `L >= 2` kid sites. -/
theorem blockProdD_le10 (L : ℕ) (hL : 2 ≤ L) : blockProdD certTblK4s10 L ≤ (347 / 100 : ℚ) * kapD10 ^ (L - 2) := by
  by_cases h : L < 12
  · exact blockProdD_small10 ⟨L, h⟩ hL
  · obtain ⟨n, rfl⟩ : ∃ n, L = 12 + n := ⟨L - 12, by omega⟩
    have := blockProdD_ge10 n
    rwa [show 12 + n - 2 = 10 + n by omega]

/-- The same at s16. -/
theorem blockProdD_le16 (L : ℕ) (hL : 2 ≤ L) : blockProdD certTblK4s16 L ≤ (141 / 50 : ℚ) * kapD16 ^ (L - 2) := by
  by_cases h : L < 12
  · exact blockProdD_small16 ⟨L, h⟩ hL
  · obtain ⟨n, rfl⟩ : ∃ n, L = 12 + n := ⟨L - 12, by omega⟩
    have := blockProdD_ge16 n
    rwa [show 12 + n - 2 = 10 + n by omega]

#print axioms blockProdD_succ
#print axioms fKdD_of_le
#print axioms fKD_ratio_le10
#print axioms fKD_ratio_le16
#print axioms fKD_ratio_tail10
#print axioms fKD_ratio_tail16
#print axioms blockProdD_small10
#print axioms blockProdD_small16
#print axioms blockProdD_base10
#print axioms blockProdD_base16
#print axioms blockProdD_ge10
#print axioms blockProdD_ge16
#print axioms blockProdD_le10
#print axioms blockProdD_le16


/-! ### PART 2: one doubled site in a stretch -/

/-- The type at depth `e` of a stretch with a doubled site at depth `d`. -/
def dTyD (d e : ℕ) : TyK4 :=
  if h1 : e < d then ((2 : Fin 42), ⟨min e 12, by omega⟩)
  else if h2 : e = d then ((6 : Fin 42), ⟨min d 12, by omega⟩)
  else if h3 : e - d ≤ 8 then (⟨11 + min d 12, by omega⟩, ⟨e - d, by omega⟩)
  else ((2 : Fin 42), ⟨min e 12, by omega⟩)

def fAtD (tb : CertTable TyK4) (d e : ℕ) : ℚ := tb.f (dTyD d e)

/-- The `f` product over a stretch of `L` sites (depths `L-1, ..., 0`) with a doubled site at depth `d`. -/
def dBlockProd (tb : CertTable TyK4) (d L : ℕ) : ℚ := ((List.range L).map (fAtD tb d)).prod

theorem dBlockProd_succ (tb : CertTable TyK4) (d L : ℕ) : dBlockProd tb d (L + 1) = dBlockProd tb d L * fAtD tb d L := by
  unfold dBlockProd
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

theorem dBlockProd_nonneg (tb : CertTable TyK4) (hf : ∀ t, 1 ≤ tb.f t) (d L : ℕ) : 0 ≤ dBlockProd tb d L := by
  induction L with
  | zero => simp [dBlockProd]
  | succ n ih =>
    rw [dBlockProd_succ]
    exact mul_nonneg ih (le_trans zero_le_one (hf _))

/-- Far above the doubled site every site is a deep K column. -/
theorem fAtD_deep (tb : CertTable TyK4) (d e : ℕ) (h : d + 12 ≤ e) :
    fAtD tb d e = tb.f ((2 : Fin 42), ⟨12, by omega⟩) := by
  unfold fAtD dTyD
  split_ifs
  · omega
  · omega
  · omega
  · have h2 : (⟨min e 12, by omega⟩ : Fin 13) = ⟨12, by omega⟩ := Fin.ext (by show min e 12 = 12; omega)
    rw [h2]

/-- The stretch product splits at the doubled site: right part (a plain K block), the doubled site, left part. -/
theorem dBlockProd_split (tb : CertTable TyK4) (d m : ℕ) :
    dBlockProd tb d (d + 1 + m) = blockProdD tb d * (fAtD tb d d * ((List.range m).map (fun j => fAtD tb d (d + 1 + j))).prod) := by
  have hR : ((List.range d).map (fAtD tb d)).prod = blockProdD tb d := by
    unfold blockProdD
    congr 1
    apply List.map_congr_left
    intro e he
    have h1 : e < d := List.mem_range.1 he
    unfold fAtD dTyD fKdD
    rw [dif_pos h1]
  unfold dBlockProd
  rw [List.range_add, List.map_append, List.prod_append, List.range_succ, List.map_append, List.prod_append, hR]
  simp [List.map_map, Function.comp_def, mul_assoc]

theorem dTyD_self (d : ℕ) : dTyD d d = ((6 : Fin 42), ⟨min d 12, by omega⟩) := by
  unfold dTyD
  rw [dif_neg (lt_irrefl d), dif_pos rfl]

/-- The doubled-site part does not depend on `d` once `d >= 12`. -/
theorem dBlock_shift (tb : CertTable TyK4) (d m : ℕ) (hd : 12 ≤ d) :
    fAtD tb d d * ((List.range m).map (fun j => fAtD tb d (d + 1 + j))).prod =
      fAtD tb 12 12 * ((List.range m).map (fun j => fAtD tb 12 (12 + 1 + j))).prod := by
  have h0 : fAtD tb d d = fAtD tb 12 12 := by
    unfold fAtD
    rw [dTyD_self, dTyD_self]
    have h2 : (⟨min d 12, by omega⟩ : Fin 13) = ⟨min 12 12, by omega⟩ := Fin.ext (by show min d 12 = min 12 12; omega)
    rw [h2]
  have hj : ∀ j ∈ List.range m, fAtD tb d (d + 1 + j) = fAtD tb 12 (12 + 1 + j) := by
    intro j _
    unfold fAtD dTyD
    split_ifs <;> first
      | omega
      | (congr 1; refine Prod.ext ?_ ?_ <;> (apply Fin.ext; (try simp); (try omega)))
  rw [h0, List.map_congr_left hj]

/-- Deep extension: every extra deep site multiplies by at most `kappa`. -/
theorem dBlockProd_deep (tb : CertTable TyK4) (hf : ∀ t, 1 ≤ tb.f t) (kap : ℚ)
    (h12 : tb.f ((2 : Fin 42), ⟨12, by omega⟩) ≤ kap) (d n : ℕ) :
    dBlockProd tb d (d + 12 + n) ≤ dBlockProd tb d (d + 12) * kap ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk0 : (0 : ℚ) ≤ tb.f ((2 : Fin 42), ⟨12, by omega⟩) := le_trans zero_le_one (hf _)
    have hkap : (0 : ℚ) ≤ kap := le_trans hk0 h12
    have hP0 := dBlockProd_nonneg tb hf d (d + 12)
    rw [show d + 12 + (n + 1) = (d + 12 + n) + 1 by omega, dBlockProd_succ, fAtD_deep tb d (d + 12 + n) (by omega)]
    calc dBlockProd tb d (d + 12 + n) * tb.f ((2 : Fin 42), ⟨12, by omega⟩)
        ≤ (dBlockProd tb d (d + 12) * kap ^ n) * kap := mul_le_mul ih h12 hk0 (mul_nonneg hP0 (pow_nonneg hkap n))
      _ = dBlockProd tb d (d + 12) * kap ^ (n + 1) := by ring

theorem hf1_nat_K4s10 : ∀ (k : Fin 42) (e : Fin 13), 1 ≤ certTblK4s10.f (k, e) := by decide +kernel

theorem hf1_K4s10 : ∀ t : TyK4, 1 ≤ certTblK4s10.f t := fun t => hf1_nat_K4s10 t.1 t.2

theorem h12_K4s10 : certTblK4s10.f ((2 : Fin 42), ⟨12, by omega⟩) ≤ kapD10 := by
  have := fKD_ratio_tail10 ⟨12, by omega⟩ (by show 4 ≤ 12; omega)
  have hk : (0 : ℚ) < kapD10 := by unfold kapD10; norm_num
  nlinarith

/-- The finite part: `d <= 11` and the left part of length at most 11. -/
theorem dFin10 : ∀ d : Fin 12, ∀ m : Fin 12, 1 ≤ d.val + m.val →
    dBlockProd certTblK4s10 d.val (d.val + 1 + m.val) ≤ (137 / 20 : ℚ) * kapD10 ^ (d.val + m.val - 1) := by
  decide +kernel

/-- The doubled-site part for `d >= 12`, left part of length at most 11, against the plain block bound. -/
theorem dFinZ10 : ∀ m : Fin 12,
    (347 / 100 : ℚ) * (fAtD certTblK4s10 12 12 * ((List.range m.val).map (fun j => fAtD certTblK4s10 12 (12 + 1 + j))).prod) ≤
      (137 / 20 : ℚ) * kapD10 ^ (m.val + 1) := by
  decide +kernel

theorem dBlockProd_fin10 (d m : ℕ) (hm : m ≤ 11) (h1 : 1 ≤ d + m) :
    dBlockProd certTblK4s10 d (d + 1 + m) ≤ (137 / 20 : ℚ) * kapD10 ^ (d + m - 1) := by
  by_cases hd : d ≤ 11
  · exact dFin10 ⟨d, by omega⟩ ⟨m, by omega⟩ h1
  · have h12 : 12 ≤ d := by omega
    rw [dBlockProd_split, dBlock_shift _ d m h12]
    have hB := blockProdD_le10 d (by omega)
    have hZ := dFinZ10 ⟨m, by omega⟩
    have hkap : (0 : ℚ) < kapD10 := by unfold kapD10; norm_num
    have hZ0 : (0 : ℚ) ≤ fAtD certTblK4s10 12 12 * ((List.range m).map (fun j => fAtD certTblK4s10 12 (12 + 1 + j))).prod := by
      have hp : ∀ x ∈ (List.range m).map (fun j => fAtD certTblK4s10 12 (12 + 1 + j)), (0 : ℚ) ≤ x := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        exact le_trans zero_le_one (hf1_K4s10 _)
      exact mul_nonneg (le_trans zero_le_one (hf1_K4s10 _)) (List.prod_nonneg hp)
    calc blockProdD certTblK4s10 d * (fAtD certTblK4s10 12 12 * ((List.range m).map (fun j => fAtD certTblK4s10 12 (12 + 1 + j))).prod)
        ≤ ((347 / 100 : ℚ) * kapD10 ^ (d - 2)) * (fAtD certTblK4s10 12 12 * ((List.range m).map (fun j => fAtD certTblK4s10 12 (12 + 1 + j))).prod) :=
          mul_le_mul_of_nonneg_right hB hZ0
      _ = kapD10 ^ (d - 2) * ((347 / 100 : ℚ) * (fAtD certTblK4s10 12 12 * ((List.range m).map (fun j => fAtD certTblK4s10 12 (12 + 1 + j))).prod)) := by ring
      _ ≤ kapD10 ^ (d - 2) * ((137 / 20 : ℚ) * kapD10 ^ (m + 1)) := mul_le_mul_of_nonneg_left hZ (pow_nonneg hkap.le _)
      _ = (137 / 20 : ℚ) * kapD10 ^ (d + m - 1) := by
          have e : kapD10 ^ (d + m - 1) = kapD10 ^ (d - 2) * kapD10 ^ (m + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [e]; ring

/-- A K stretch with ONE doubled site at depth `d` (s10): `f`-product at most `6.85 * kappa_s^(L-2)`. -/
theorem dBlockProd_le10 (d L : ℕ) (hdL : d < L) (hL : 2 ≤ L) :
    dBlockProd certTblK4s10 d L ≤ (137 / 20 : ℚ) * kapD10 ^ (L - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = d + 1 + m := ⟨L - 1 - d, by omega⟩
  have hkap : (0 : ℚ) < kapD10 := by unfold kapD10; norm_num
  by_cases hm : m ≤ 11
  · have := dBlockProd_fin10 d m hm (by omega)
    rwa [show d + 1 + m - 2 = d + m - 1 by omega]
  · obtain ⟨n, rfl⟩ : ∃ n, m = 11 + n := ⟨m - 11, by omega⟩
    have h0 := dBlockProd_fin10 d 11 (by omega) (by omega)
    have h1 := dBlockProd_deep certTblK4s10 hf1_K4s10 kapD10 h12_K4s10 d n
    rw [show d + 1 + (11 + n) = d + 12 + n by omega]
    calc dBlockProd certTblK4s10 d (d + 12 + n) ≤ dBlockProd certTblK4s10 d (d + 12) * kapD10 ^ n := h1
      _ ≤ ((137 / 20 : ℚ) * kapD10 ^ (d + 11 - 1)) * kapD10 ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hkap.le n)
          have e : d + 1 + 11 = d + 12 := by omega
          rw [e] at h0
          exact h0
      _ = (137 / 20 : ℚ) * kapD10 ^ (d + 12 + n - 2) := by
          rw [show d + 12 + n - 2 = (d + 11 - 1) + n by omega, pow_add]; ring

theorem hf1_nat_K4s16 : ∀ (k : Fin 42) (e : Fin 13), 1 ≤ certTblK4s16.f (k, e) := by decide +kernel

theorem hf1_K4s16 : ∀ t : TyK4, 1 ≤ certTblK4s16.f t := fun t => hf1_nat_K4s16 t.1 t.2

theorem h12_K4s16 : certTblK4s16.f ((2 : Fin 42), ⟨12, by omega⟩) ≤ kapD16 := by
  have := fKD_ratio_tail16 ⟨12, by omega⟩ (by show 4 ≤ 12; omega)
  have hk : (0 : ℚ) < kapD16 := by unfold kapD16; norm_num
  nlinarith

/-- The finite part: `d <= 11` and the left part of length at most 11. -/
theorem dFin16 : ∀ d : Fin 12, ∀ m : Fin 12, 1 ≤ d.val + m.val →
    dBlockProd certTblK4s16 d.val (d.val + 1 + m.val) ≤ (138 / 25 : ℚ) * kapD16 ^ (d.val + m.val - 1) := by
  decide +kernel

/-- The doubled-site part for `d >= 12`, left part of length at most 11, against the plain block bound. -/
theorem dFinZ16 : ∀ m : Fin 12,
    (141 / 50 : ℚ) * (fAtD certTblK4s16 12 12 * ((List.range m.val).map (fun j => fAtD certTblK4s16 12 (12 + 1 + j))).prod) ≤
      (138 / 25 : ℚ) * kapD16 ^ (m.val + 1) := by
  decide +kernel

theorem dBlockProd_fin16 (d m : ℕ) (hm : m ≤ 11) (h1 : 1 ≤ d + m) :
    dBlockProd certTblK4s16 d (d + 1 + m) ≤ (138 / 25 : ℚ) * kapD16 ^ (d + m - 1) := by
  by_cases hd : d ≤ 11
  · exact dFin16 ⟨d, by omega⟩ ⟨m, by omega⟩ h1
  · have h12 : 12 ≤ d := by omega
    rw [dBlockProd_split, dBlock_shift _ d m h12]
    have hB := blockProdD_le16 d (by omega)
    have hZ := dFinZ16 ⟨m, by omega⟩
    have hkap : (0 : ℚ) < kapD16 := by unfold kapD16; norm_num
    have hZ0 : (0 : ℚ) ≤ fAtD certTblK4s16 12 12 * ((List.range m).map (fun j => fAtD certTblK4s16 12 (12 + 1 + j))).prod := by
      have hp : ∀ x ∈ (List.range m).map (fun j => fAtD certTblK4s16 12 (12 + 1 + j)), (0 : ℚ) ≤ x := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        exact le_trans zero_le_one (hf1_K4s16 _)
      exact mul_nonneg (le_trans zero_le_one (hf1_K4s16 _)) (List.prod_nonneg hp)
    calc blockProdD certTblK4s16 d * (fAtD certTblK4s16 12 12 * ((List.range m).map (fun j => fAtD certTblK4s16 12 (12 + 1 + j))).prod)
        ≤ ((141 / 50 : ℚ) * kapD16 ^ (d - 2)) * (fAtD certTblK4s16 12 12 * ((List.range m).map (fun j => fAtD certTblK4s16 12 (12 + 1 + j))).prod) :=
          mul_le_mul_of_nonneg_right hB hZ0
      _ = kapD16 ^ (d - 2) * ((141 / 50 : ℚ) * (fAtD certTblK4s16 12 12 * ((List.range m).map (fun j => fAtD certTblK4s16 12 (12 + 1 + j))).prod)) := by ring
      _ ≤ kapD16 ^ (d - 2) * ((138 / 25 : ℚ) * kapD16 ^ (m + 1)) := mul_le_mul_of_nonneg_left hZ (pow_nonneg hkap.le _)
      _ = (138 / 25 : ℚ) * kapD16 ^ (d + m - 1) := by
          have e : kapD16 ^ (d + m - 1) = kapD16 ^ (d - 2) * kapD16 ^ (m + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [e]; ring

/-- A K stretch with ONE doubled site at depth `d` (s16): `f`-product at most `5.52 * kappa_s^(L-2)`. -/
theorem dBlockProd_le16 (d L : ℕ) (hdL : d < L) (hL : 2 ≤ L) :
    dBlockProd certTblK4s16 d L ≤ (138 / 25 : ℚ) * kapD16 ^ (L - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = d + 1 + m := ⟨L - 1 - d, by omega⟩
  have hkap : (0 : ℚ) < kapD16 := by unfold kapD16; norm_num
  by_cases hm : m ≤ 11
  · have := dBlockProd_fin16 d m hm (by omega)
    rwa [show d + 1 + m - 2 = d + m - 1 by omega]
  · obtain ⟨n, rfl⟩ : ∃ n, m = 11 + n := ⟨m - 11, by omega⟩
    have h0 := dBlockProd_fin16 d 11 (by omega) (by omega)
    have h1 := dBlockProd_deep certTblK4s16 hf1_K4s16 kapD16 h12_K4s16 d n
    rw [show d + 1 + (11 + n) = d + 12 + n by omega]
    calc dBlockProd certTblK4s16 d (d + 12 + n) ≤ dBlockProd certTblK4s16 d (d + 12) * kapD16 ^ n := h1
      _ ≤ ((138 / 25 : ℚ) * kapD16 ^ (d + 11 - 1)) * kapD16 ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hkap.le n)
          have e : d + 1 + 11 = d + 12 := by omega
          rw [e] at h0
          exact h0
      _ = (138 / 25 : ℚ) * kapD16 ^ (d + 12 + n - 2) := by
          rw [show d + 12 + n - 2 = (d + 11 - 1) + n by omega, pow_add]; ring

#print axioms blockProdD_succ
#print axioms fKdD_of_le
#print axioms blockProdD_le10
#print axioms blockProdD_le16
#print axioms dBlockProd_succ
#print axioms dBlockProd_nonneg
#print axioms fAtD_deep
#print axioms dBlockProd_split
#print axioms dBlock_shift
#print axioms dBlockProd_deep
#print axioms hf1_nat_K4s10
#print axioms hf1_nat_K4s16
#print axioms hf1_K4s10
#print axioms hf1_K4s16
#print axioms dTyD_self
#print axioms h12_K4s10
#print axioms h12_K4s16
#print axioms dFin10
#print axioms dFin16
#print axioms dFinZ10
#print axioms dFinZ16
#print axioms dBlockProd_fin10
#print axioms dBlockProd_fin16
#print axioms dBlockProd_le10
#print axioms dBlockProd_le16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
