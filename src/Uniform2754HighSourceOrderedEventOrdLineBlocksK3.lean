import Uniform2754HighSourceOrderedEventOrdLineCertK3
import Uniform2754HighSourceOrderedEventOrdKBlockProd
/-!
Stage 3a of the K3 certificate: the product of `f` over a stage-1 line as a product over its maximal heavy stretches
(danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket Mathlib import.  Imports OrdLineCertK3 and Amine's
OrdKBlockProd (`fKd`, `blockProdK3`).

`Pf_add` splits a product over the line.  `hrCap_spec`, `hrCap_eq_min`, `eK_block` : the depth `eK` along a heavy
stretch of exact length `L` starting at `i` is `min (L - 1 - d) 12` at `i + d`, so (`Pf_block`) the product of `f`
over the stretch is exactly `blockProdK3 tb L`.  `blocksIn p m i` : the lengths of the maximal heavy stretches of the
window `[i, i + m)`.  `Pf_tyK3_le` : for a stage-1 line (nothing zeroed, first site and cut quiet),

  Pf (f o tyK3 p) 2048 0 <= f_B ^ 2047 * f_Bp * prod over L in blocksIn p 2047 0 of (f_BK * blockProdK3 tb L).

With `blockProdK3_le10/16` (OrdKBlockProd) this is the upper side of the ratio (R); the lower side counts the kid sites
`sum of blocksIn = card H` against the runs of the slice (stage 3b, 3c).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Products over the line: splitting, heavy stretches -/

theorem Pf_add (f : ℕ → ℚ) : ∀ a b i, Pf f (a + b) i = Pf f a i * Pf f b (i + a) := by
  intro a
  induction a with
  | zero => intro b i; simp [Pf]
  | succ a ih =>
    intro b i
    rw [show a + 1 + b = (a + b) + 1 by omega, Pf, Pf, ih b (i + 1), mul_assoc, show i + 1 + a = i + (a + 1) by omega]

/-- The sites counted by `hrCap` are heavy, and the site after the count is not heavy unless the fuel ran out. -/
theorem hrCap_spec (p : Pat) : ∀ n i, (∀ d, d < hrCap p n i → p.hv (i + d) = true) ∧
    (hrCap p n i < n → p.hv (i + hrCap p n i) = false) := by
  intro n
  induction n with
  | zero => intro i; simp [hrCap]
  | succ n ih =>
    intro i
    by_cases h : p.hv i = true
    · rw [hrCap_of_hv p n i h]
      obtain ⟨ih1, ih2⟩ := ih (i + 1)
      refine ⟨?_, ?_⟩
      · intro d hd
        cases d with
        | zero => simpa using h
        | succ d => rw [show i + (d + 1) = i + 1 + d by omega]; exact ih1 d (by omega)
      · intro hlt
        rw [show i + (1 + hrCap p n (i + 1)) = i + 1 + hrCap p n (i + 1) by omega]
        exact ih2 (by omega)
    · have h' : p.hv i = false := by simpa using h
      rw [hrCap_of_not_hv p _ i h']
      exact ⟨fun d hd => absurd hd (Nat.not_lt_zero d), fun _ => by simpa using h'⟩

/-- The count of a heavy stretch of exact length `L` (heavy at `i .. i + L - 1`, not heavy at `i + L`) is `min L n`. -/
theorem hrCap_eq_min (p : Pat) : ∀ n i L, (∀ d, d < L → p.hv (i + d) = true) → p.hv (i + L) = false →
    hrCap p n i = min L n := by
  intro n
  induction n with
  | zero => intro i L _ _; simp [hrCap]
  | succ n ih =>
    intro i L hL hend
    cases L with
    | zero =>
      rw [hrCap_of_not_hv p _ i (by simpa using hend)]
      simp
    | succ L =>
      have hi : p.hv i = true := by simpa using hL 0 (by omega)
      rw [hrCap_of_hv p n i hi, ih (i + 1) L (fun d hd => by rw [show i + 1 + d = i + (d + 1) by omega]; exact hL (d + 1) (by omega))
        (by rw [show i + 1 + L = i + (L + 1) by omega]; exact hend)]
      omega

/-- The depth of the sites of a heavy stretch of exact length `L` starting at `i`: `min (L - 1 - d) 12` at `i + d`. -/
theorem eK_block (p : Pat) (i L : ℕ) (hL : ∀ d, d < L → p.hv (i + d) = true) (hend : p.hv (i + L) = false)
    (d : ℕ) (hd : d < L) : eK p (i + d) = min (L - 1 - d) 12 := by
  unfold eK
  rw [hrCap_eq_min p 13 (i + d) (L - d) (fun d' hd' => by rw [show i + d + d' = i + (d + d') by omega]; exact hL _ (by omega))
    (by rw [show i + d + (L - d) = i + L by omega]; exact hend)]
  omega

theorem list_prod_nonneg : ∀ l : List ℚ, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.prod
  | [], _ => by simp
  | x :: l, h => by
    rw [List.prod_cons]
    exact mul_nonneg (h x (List.mem_cons_self ..)) (list_prod_nonneg l (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem list_prod_map_range (g : ℕ → ℚ) : ∀ n, ((List.range n).map g).prod = ∏ j ∈ Finset.range n, g j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, Finset.prod_range_succ, ih]; simp

theorem blockProdK3_nonneg (tb : CertTable TyK3) (hf1 : ∀ t, 1 ≤ tb.f t) (L : ℕ) : 0 ≤ blockProdK3 tb L := by
  unfold blockProdK3
  apply list_prod_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨d, _, rfl⟩ := hx
  exact le_trans zero_le_one (hf1 _)

/-- The product of `f` over a heavy stretch of exact length `L` (nothing zeroed, inside the line) is Amine's block
product `blockProdK3 tb L`. -/
theorem Pf_block (tb : CertTable TyK3) (p : Pat) (hz : ∀ j, p.zero j = false) (i L : ℕ) (hiL : i + L ≤ 2048)
    (hL : ∀ d, d < L → p.hv (i + d) = true) (hend : p.hv (i + L) = false) :
    Pf (fun j => tb.f (tyK3 p j)) L i = blockProdK3 tb L := by
  rw [Pf_eq_prod]
  unfold blockProdK3
  rw [list_prod_map_range]
  refine Finset.prod_nbij' (fun d => L - 1 - d) (fun d => L - 1 - d) ?_ ?_ ?_ ?_ ?_
  · intro d hd; rw [Finset.mem_range] at hd ⊢; omega
  · intro d hd; rw [Finset.mem_range] at hd ⊢; omega
  · intro d hd; rw [Finset.mem_range] at hd; omega
  · intro d hd; rw [Finset.mem_range] at hd; omega
  · intro d hd
    rw [Finset.mem_range] at hd
    have hhv := hL d hd
    have hzero : p.zero (i + d) = false := hz _
    have hhit : p.hit (i + d) = true := by
      simp [Pat.hv, hzero] at hhv
      exact hhv
    have he := eK_block p i L hL hend d hd
    unfold fKd
    simp only [tyK3, show i + d ≠ 2048 by omega, show ¬ 2049 ≤ i + d by omega, if_false, hzero, Bool.false_eq_true, hhit,
      if_true]
    congr 2
    exact Fin.ext he

/-! ### The maximal heavy stretches of a window -/

/-- The lengths of the maximal heavy stretches of the window `[i, i + m)`, scanned with fuel `k` (use `k = m`). -/
def blocksAux (p : Pat) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, m, i =>
    if m = 0 then []
    else if p.hv i then hrCap p m i :: blocksAux p k (m - hrCap p m i) (i + hrCap p m i)
    else blocksAux p k (m - 1) (i + 1)

/-- The lengths of the maximal heavy stretches of the window `[i, i + m)`. -/
def blocksIn (p : Pat) (m i : ℕ) : List ℕ := blocksAux p m m i

/-- The product of `f` over a window of the line (sites below `2047`, nothing zeroed, the site after the window not
heavy), with the `BK` factor of a stretch starting at the window's first site added: at most `f_B` per site times, per
maximal heavy stretch, `f_BK` times the block product.  The `BK` site before a stretch is counted in the window. -/
theorem Pf_tyK3_le_aux (tb : CertTable TyK3) (hf1 : ∀ t, 1 ≤ tb.f t) (p : Pat) (hz : ∀ j, p.zero j = false) :
    ∀ k m i, m ≤ k → i + m ≤ 2047 → p.hv (i + m) = false →
      Pf (fun j => tb.f (tyK3 p j)) m i * (if p.hv i then tb.f ((35 : Fin 40), (0 : Fin 13)) else 1) ≤
        tb.f ((0 : Fin 40), (0 : Fin 13)) ^ m *
          ((blocksAux p k m i).map (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod := by
  have hB1 : 1 ≤ tb.f ((0 : Fin 40), (0 : Fin 13)) := hf1 _
  have hBK1 : 1 ≤ tb.f ((35 : Fin 40), (0 : Fin 13)) := hf1 _
  have hB0 : 0 ≤ tb.f ((0 : Fin 40), (0 : Fin 13)) := le_trans zero_le_one hB1
  have hBK0 : 0 ≤ tb.f ((35 : Fin 40), (0 : Fin 13)) := le_trans zero_le_one hBK1
  have hPf0 : ∀ m i, 0 ≤ Pf (fun j => tb.f (tyK3 p j)) m i := fun m i => le_of_lt (Pf_pos (fun j => hf1 _) m i)
  have hprod0 : ∀ l : List ℕ, 0 ≤ (l.map (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod := by
    intro l
    apply list_prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨L, _, rfl⟩ := hx
    exact mul_nonneg hBK0 (blockProdK3_nonneg tb hf1 L)
  intro k
  induction k with
  | zero =>
    intro m i hm _ hend
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.add_zero] at hend
    simp [Pf, blocksAux, hend]
  | succ k ih =>
    intro m i hm hi hend
    cases m with
    | zero =>
      simp only [Nat.add_zero] at hend
      simp [Pf, blocksAux, hend]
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
        have hblk : blocksAux p (k + 1) (m + 1) i = L :: blocksAux p k (m + 1 - L) (i + L) := by
          simp [blocksAux, hv, hLdef]
        rw [hblk, List.map_cons, List.prod_cons, if_pos hv]
        have hsplit : Pf (fun j => tb.f (tyK3 p j)) (m + 1) i =
            blockProdK3 tb L * Pf (fun j => tb.f (tyK3 p j)) (m + 1 - L) (i + L) := by
          rw [show m + 1 = L + (m + 1 - L) by omega, Pf_add, Pf_block tb p hz i L (by omega) hspec1 hendL]
          congr 2
          omega
        have hih := ih (m + 1 - L) (i + L) (by omega) (by omega) (by rw [show i + L + (m + 1 - L) = i + (m + 1) by omega]; exact hend)
        rw [if_neg (by simp [hendL]), mul_one] at hih
        have hbp0 := blockProdK3_nonneg tb hf1 L
        calc Pf (fun j => tb.f (tyK3 p j)) (m + 1) i * tb.f ((35 : Fin 40), (0 : Fin 13))
            = blockProdK3 tb L * tb.f ((35 : Fin 40), (0 : Fin 13)) * Pf (fun j => tb.f (tyK3 p j)) (m + 1 - L) (i + L) := by
              rw [hsplit]; ring
          _ ≤ blockProdK3 tb L * tb.f ((35 : Fin 40), (0 : Fin 13)) *
              (tb.f ((0 : Fin 40), (0 : Fin 13)) ^ (m + 1 - L) *
                ((blocksAux p k (m + 1 - L) (i + L)).map
                  (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod) :=
              mul_le_mul_of_nonneg_left hih (mul_nonneg hbp0 hBK0)
          _ ≤ blockProdK3 tb L * tb.f ((35 : Fin 40), (0 : Fin 13)) *
              (tb.f ((0 : Fin 40), (0 : Fin 13)) ^ (m + 1) *
                ((blocksAux p k (m + 1 - L) (i + L)).map
                  (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod) := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hbp0 hBK0)
              apply mul_le_mul_of_nonneg_right _ (hprod0 _)
              exact pow_le_pow_right₀ hB1 (by omega)
          _ = _ := by ring
      · -- a background site at `i`
        have hv' : p.hv i = false := by simpa using hv
        have hblk : blocksAux p (k + 1) (m + 1) i = blocksAux p k m (i + 1) := by
          simp [blocksAux, hv']
        rw [hblk, if_neg (by simp [hv']), mul_one]
        have hzero : p.zero i = false := hz i
        have hhit : p.hit i = false := by
          simp [Pat.hv, hzero] at hv'
          exact hv'
        have hih := ih m (i + 1) (by omega) (by omega) (by rw [show i + 1 + m = i + (m + 1) by omega]; exact hend)
        have hty : tyK3 p i = if p.hv (i + 1) then ((35 : Fin 40), (0 : Fin 13)) else ((0 : Fin 40), (0 : Fin 13)) := by
          simp only [tyK3, show i ≠ 2048 by omega, show ¬ 2049 ≤ i by omega, show i ≠ 2047 by omega, if_false, hzero,
            Bool.false_eq_true, hhit]
        rw [Pf, hty, pow_succ]
        by_cases hv1 : p.hv (i + 1) = true
        · rw [if_pos hv1] at hih ⊢
          calc tb.f ((35 : Fin 40), (0 : Fin 13)) * Pf (fun j => tb.f (tyK3 p j)) m (i + 1)
              = Pf (fun j => tb.f (tyK3 p j)) m (i + 1) * tb.f ((35 : Fin 40), (0 : Fin 13)) := by ring
            _ ≤ tb.f ((0 : Fin 40), (0 : Fin 13)) ^ m *
                ((blocksAux p k m (i + 1)).map (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod := hih
            _ ≤ tb.f ((0 : Fin 40), (0 : Fin 13)) ^ m * tb.f ((0 : Fin 40), (0 : Fin 13)) *
                ((blocksAux p k m (i + 1)).map (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod := by
                apply mul_le_mul_of_nonneg_right _ (hprod0 _)
                exact le_mul_of_one_le_right (pow_nonneg hB0 m) hB1
        · have hv1' : p.hv (i + 1) = false := by simpa using hv1
          rw [if_neg (by simp [hv1']), mul_one] at hih
          rw [if_neg (by simp [hv1'])]
          calc tb.f ((0 : Fin 40), (0 : Fin 13)) * Pf (fun j => tb.f (tyK3 p j)) m (i + 1)
              ≤ tb.f ((0 : Fin 40), (0 : Fin 13)) * (tb.f ((0 : Fin 40), (0 : Fin 13)) ^ m *
                ((blocksAux p k m (i + 1)).map (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod) :=
                mul_le_mul_of_nonneg_left hih hB0
            _ = _ := by ring

/-- The product of `f` over the whole stage-1 line (quiet cut, first site not heavy, nothing zeroed): at most
`f_B ^ 2047 * f_Bp` times, per maximal heavy stretch, `f_BK` times Amine's block product. -/
theorem Pf_tyK3_le (tb : CertTable TyK3) (hf1 : ∀ t, 1 ≤ tb.f t) (p : Pat) (hz : ∀ j, p.zero j = false)
    (h0 : p.hv 0 = false) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false) :
    Pf (fun j => tb.f (tyK3 p j)) 2048 0 ≤
      tb.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * tb.f ((38 : Fin 40), (0 : Fin 13)) *
        ((blocksIn p 2047 0).map (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod := by
  have h47 : tyK3 p 2047 = ((38 : Fin 40), (0 : Fin 13)) := by
    have hzero : p.zero 2047 = false := hz _
    have hhit : p.hit 2047 = false := by
      simp [Pat.hv, hzero] at hq7
      exact hq7
    simp [tyK3, hzero, hhit, hq8]
  have hmain := Pf_tyK3_le_aux tb hf1 p hz 2047 2047 0 le_rfl (by norm_num) hq7
  rw [if_neg (by simp [h0]), mul_one] at hmain
  have h1 : Pf (fun j => tb.f (tyK3 p j)) 1 (0 + 2047) = tb.f ((38 : Fin 40), (0 : Fin 13)) := by
    simp [Pf, h47]
  rw [show (2048 : ℕ) = 2047 + 1 by norm_num, Pf_add (fun j => tb.f (tyK3 p j)) 2047 1 0, h1]
  unfold blocksIn
  have hBp0 : 0 ≤ tb.f ((38 : Fin 40), (0 : Fin 13)) := le_trans zero_le_one (hf1 _)
  calc Pf (fun j => tb.f (tyK3 p j)) 2047 0 * tb.f ((38 : Fin 40), (0 : Fin 13))
      ≤ (tb.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 *
          ((blocksAux p 2047 2047 0).map (fun L => tb.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 tb L)).prod) *
          tb.f ((38 : Fin 40), (0 : Fin 13)) := mul_le_mul_of_nonneg_right hmain hBp0
    _ = _ := by ring

#print axioms Pf_add
#print axioms list_prod_nonneg
#print axioms list_prod_map_range
#print axioms hrCap_spec
#print axioms hrCap_eq_min
#print axioms eK_block
#print axioms Pf_block
#print axioms Pf_tyK3_le_aux
#print axioms Pf_tyK3_le

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
