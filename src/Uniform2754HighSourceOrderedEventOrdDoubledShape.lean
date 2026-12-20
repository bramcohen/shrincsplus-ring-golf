import Uniform2754HighSourceOrderedEventOrdPairBlockProd
/-!
Position-indexed form of the doubled stretch bounds, exactly in Dan's shape (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Stacked on OrdPairBlockProd (and so OrdDoubledBlockProd, OrdCertTableK4).  A stretch of `L` heavy sites at positions `i = 0..L-1` (left to right), depth of
position `i` is `L - 1 - i`.  `dblTyK4 L q i` (single doubled site at position `q`), `pairTyK4 L q i` (doubled sites at `q` and `q + 2`), `dblProdK4`, `pairProdK4`
are the products of `f` over `List.range L`.  Bridge: `dblProdK4_eq`, `pairProdK4_eq` (reversal of the depth-indexed products of the previous pieces).
Bounds for all `L`: `dblProdK4_le10/16` (`2 <= L`), `pairProdK4_le10/16` (`q + 2 < L`), `dblProdK4_one10/16` (`L = 1`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def llKind (d : ℕ) : ℕ := if d ≤ 10 then 24 + d else 29 + d

/-- Single doubled site at position `q` of `L` heavy sites; type at position `i`. -/
def dblTyK4 (L q i : ℕ) : TyK4 :=
  if q < i then ((2 : Fin 42), ⟨min (L - 1 - i) 12, by omega⟩)
  else if i = q then ((6 : Fin 42), ⟨min (L - 1 - q) 12, by omega⟩)
  else if h : q ≤ i + 8 then (⟨11 + min (L - 1 - q) 12, by omega⟩, ⟨q - i, by omega⟩)
  else ((2 : Fin 42), ⟨min (L - 1 - i) 12, by omega⟩)

/-- Doubled pair at positions `q` and `q + 2`. -/
def pairTyK4 (L q i : ℕ) : TyK4 :=
  if q + 2 < i then ((2 : Fin 42), ⟨min (L - 1 - i) 12, by omega⟩)
  else if i = q + 2 then ((6 : Fin 42), ⟨min (L - 1 - (q + 2)) 12, by omega⟩)
  else if i = q + 1 then ((7 : Fin 42), ⟨min (L - 1 - (q + 2)) 12, by omega⟩)
  else if i = q then ((8 : Fin 42), ⟨min (L - 1 - (q + 2)) 12, by omega⟩)
  else if h : q ≤ i + 8 then
    (⟨(if min (L - 1 - (q + 2)) 12 ≤ 10 then 24 + min (L - 1 - (q + 2)) 12 else 29 + min (L - 1 - (q + 2)) 12), by split_ifs <;> omega⟩,
      ⟨q - i, by omega⟩)
  else ((2 : Fin 42), ⟨min (L - 1 - i) 12, by omega⟩)

def dblProdK4 (tb : CertTable TyK4) (L q : ℕ) : ℚ := ((List.range L).map (fun i => tb.f (dblTyK4 L q i))).prod
def pairProdK4 (tb : CertTable TyK4) (L q : ℕ) : ℚ := ((List.range L).map (fun i => tb.f (pairTyK4 L q i))).prod

/-- Reversing the index of a product over `range L`. -/
theorem prod_range_rev (L : ℕ) : ∀ g : ℕ → ℚ, ((List.range L).map (fun i => g (L - 1 - i))).prod = ((List.range L).map g).prod := by
  induction L with
  | zero => intro g; simp
  | succ L ih =>
    intro g
    have h1 : ((List.range L).map (fun i => g (L + 1 - 1 - i))).prod = ((List.range L).map (fun e => g (e + 1))).prod := by
      rw [← ih (fun e => g (e + 1))]
      congr 1
      apply List.map_congr_left
      intro i hi
      have := List.mem_range.1 hi
      show g (L + 1 - 1 - i) = g (L - 1 - i + 1)
      congr 1
      omega
    have h2 : ((List.range (L + 1)).map g).prod = g 0 * ((List.range L).map (fun e => g (e + 1))).prod := by
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def]
    have h3 : ((List.range (L + 1)).map (fun i => g (L + 1 - 1 - i))).prod =
        ((List.range L).map (fun i => g (L + 1 - 1 - i))).prod * g 0 := by
      rw [List.range_succ]
      simp
    rw [h3, h1, h2]
    ring

theorem dblTyK4_eq (L q i : ℕ) (hq : q < L) (hi : i < L) : dblTyK4 L q i = dTyD (L - 1 - q) (L - 1 - i) := by
  unfold dblTyK4 dTyD
  split_ifs <;> first
    | omega
    | rfl
    | (refine Prod.ext ?_ ?_ <;> refine Fin.ext ?_ <;> simp <;> omega)

theorem pairTyK4_eq (L q i : ℕ) (hq : q + 2 < L) (hi : i < L) : pairTyK4 L q i = pTy (L - 1 - (q + 2)) (L - 1 - i) := by
  unfold pairTyK4 pTy
  by_cases h1 : q + 2 < i
  · rw [if_pos h1, if_pos (show L - 1 - i < L - 1 - (q + 2) by omega)]
    rfl
  · by_cases h2 : i = q + 2
    · rw [if_neg h1, if_pos h2, if_neg (show ¬ (L - 1 - i < L - 1 - (q + 2)) by omega),
        if_pos (show L - 1 - i = L - 1 - (q + 2) by omega)]
      rfl
    · by_cases h3 : i = q + 1
      · rw [if_neg h1, if_neg h2, if_pos h3, if_neg (show ¬ (L - 1 - i < L - 1 - (q + 2)) by omega),
          if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2)) by omega),
          if_pos (show L - 1 - i = L - 1 - (q + 2) + 1 by omega)]
        rfl
      · by_cases h4 : i = q
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg (show ¬ (L - 1 - i < L - 1 - (q + 2)) by omega),
            if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2)) by omega),
            if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2) + 1) by omega),
            if_pos (show L - 1 - i = L - 1 - (q + 2) + 2 by omega)]
          rfl
        · by_cases h5 : q ≤ i + 8
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, dif_pos h5,
              if_neg (show ¬ (L - 1 - i < L - 1 - (q + 2)) by omega),
              if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2)) by omega),
              if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2) + 1) by omega),
              if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2) + 2) by omega),
              if_pos (show L - 1 - i - (L - 1 - (q + 2) + 2) ≤ 8 by omega)]
            refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · dsimp only [tLL]
              split_ifs <;> omega
            · dsimp only [tLL]
              omega
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, dif_neg h5,
              if_neg (show ¬ (L - 1 - i < L - 1 - (q + 2)) by omega),
              if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2)) by omega),
              if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2) + 1) by omega),
              if_neg (show ¬ (L - 1 - i = L - 1 - (q + 2) + 2) by omega),
              if_neg (show ¬ (L - 1 - i - (L - 1 - (q + 2) + 2) ≤ 8) by omega)]
            rfl

theorem dblProdK4_eq (tb : CertTable TyK4) (L q : ℕ) (hq : q < L) : dblProdK4 tb L q = dBlockProd tb (L - 1 - q) L := by
  have := prod_range_rev L (fun e => tb.f (dTyD (L - 1 - q) e))
  unfold dblProdK4 dBlockProd fAtD
  rw [← this]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  show tb.f (dblTyK4 L q i) = tb.f (dTyD (L - 1 - q) (L - 1 - i))
  rw [dblTyK4_eq L q i hq hi']

theorem pairProdK4_eq (tb : CertTable TyK4) (L q : ℕ) (hq : q + 2 < L) : pairProdK4 tb L q = pairProd tb (L - 1 - (q + 2)) L := by
  have := prod_range_rev L (fun e => tb.f (pTy (L - 1 - (q + 2)) e))
  unfold pairProdK4 pairProd fAtP
  rw [← this]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  show tb.f (pairTyK4 L q i) = tb.f (pTy (L - 1 - (q + 2)) (L - 1 - i))
  rw [pairTyK4_eq L q i hq hi']

theorem dblProdK4_le10 (L q : ℕ) (hq : q < L) (hL : 2 ≤ L) :
    dblProdK4 certTblK4s10 L q ≤ (137 / 20 : ℚ) * kapD10 ^ (L - 2) := by
  rw [dblProdK4_eq _ L q hq]
  exact dBlockProd_le10 _ L (by omega) hL

theorem pairProdK4_le10 (L q : ℕ) (hq : q + 2 < L) :
    pairProdK4 certTblK4s10 L q ≤ (337 / 25 : ℚ) * kapD10 ^ (L - 2) := by
  rw [pairProdK4_eq _ L q hq]
  exact pairProd_le10 _ L (by omega)

theorem dblProdK4_one10 : dblProdK4 certTblK4s10 1 0 ≤ 2 := by
  decide +kernel

theorem dblProdK4_le16 (L q : ℕ) (hq : q < L) (hL : 2 ≤ L) :
    dblProdK4 certTblK4s16 L q ≤ (138 / 25 : ℚ) * kapD16 ^ (L - 2) := by
  rw [dblProdK4_eq _ L q hq]
  exact dBlockProd_le16 _ L (by omega) hL

theorem pairProdK4_le16 (L q : ℕ) (hq : q + 2 < L) :
    pairProdK4 certTblK4s16 L q ≤ (1083 / 100 : ℚ) * kapD16 ^ (L - 2) := by
  rw [pairProdK4_eq _ L q hq]
  exact pairProd_le16 _ L (by omega)

theorem dblProdK4_one16 : dblProdK4 certTblK4s16 1 0 ≤ 2 := by
  decide +kernel

#print axioms prod_range_rev
#print axioms dblTyK4_eq
#print axioms pairTyK4_eq
#print axioms dblProdK4_eq
#print axioms pairProdK4_eq
#print axioms dblProdK4_le10
#print axioms pairProdK4_le10
#print axioms dblProdK4_one10
#print axioms dblProdK4_le16
#print axioms pairProdK4_le16
#print axioms dblProdK4_one16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
