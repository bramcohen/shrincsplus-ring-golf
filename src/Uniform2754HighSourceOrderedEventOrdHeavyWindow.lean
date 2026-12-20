import Uniform2754HighSourceOrderedEventOrdLineSliceK4Met

/-!
A heavy window on a doubled or touching row. The window marks a plain stretch
distinct from the stretches marked by root kids. A non-singleton or doubled
stretch contributes an additional factor of at most 0.66. If every stretch
is a plain singleton there are at least two more stretches than non-kid roots.
Together these savings pay the full option A multiplier at the usual far cut.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl

namespace HeavyWindow
abbrev Block := ℕ × List ℕ

def plain : List Block → ℕ
  | [] => 0
  | b :: bs => (if b.2 = [] then 1 else 0) + plain bs

abbrev Coord := ZMod 2049

def Far (w : Coord) (T : Finset Coord) : Prop :=
  ∀ v ∈ T, ∀ a b : ℕ, a ≤ 292 → b ≤ 292 → w + a ≠ v + b

theorem far_offsets (r : Coord) (x y : ℕ) (hx : 1022 ≤ x ∧ x ≤ 1026)
    (hy : y ≤ 6) (a b : ℕ) (ha : a ≤ 292) (hb : b ≤ 292) :
    r + (x : Coord) + a ≠ r + (y : Coord) + b := by
  intro h
  rw [add_assoc,add_assoc,add_right_inj,← Nat.cast_add,← Nat.cast_add] at h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem weights (x u v : ℚ) : ∀ bs : List Block,
    (bs.map fun b => x ^ b.1 * (if b.2 = [] then u else 1) * (if plain1 b then 1 else v)).prod =
      x ^ (bs.map Prod.fst).sum * (u ^ plain bs * v ^ cntBigD bs)
  | [] => by simp [plain,cntBigD]
  | b :: bs => by
    rw [List.map_cons,List.prod_cons,weights x u v bs,List.map_cons,List.sum_cons,pow_add]
    simp only [plain,cntBigD]
    split_ifs <;> ring

/-- Remove one factor of each kind before using the ordinary ratio bound. -/
theorem ratio (tb : CertTable TyK4) (hf : ∀ t, 1 ≤ tb.f t) (k u v K : ℚ)
    (hk : 1 ≤ k) (hk6 : k ≤ 6) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hK : 0 ≤ K) (hA : 1 ≤ k*u) (hnum : 8*K*u*v*(k*u)^2*k ≤ 9/10*6)
    (bs : List Block) (hfac : ∀ b ∈ bs, stretchFac tb b ≤ k ^ b.1 * (if b.2 = [] then u else 1) * (if plain1 b then 1 else v))
    (N R rho : ℕ) (hsum : (bs.map Prod.fst).sum ≤ N + R + rho) (hR : 1 ≤ R)
    (hrho : rho ≤ 2) (hp : rho+1 ≤ plain bs) (huv : u ≤ v) (hd : rho+2 ≤ (bs.map Prod.fst).sum) :
    K * (bs.map (stretchFac tb)).prod ≤ 9/80 * 6^R * k^N := by
  have hk0 := le_trans zero_le_one hk
  have hprod := list_prod_le_of_le' bs _ _
    (fun b _ => mul_nonneg (le_trans zero_le_one (hf _)) (stretchProdK4_nonneg _ hf _ _)) hfac
  rw [weights] at hprod
  have hpow : k ^ (bs.map Prod.fst).sum ≤ k ^ (R+rho) * k ^ N := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hk (by omega)
  have hx : u ^ plain bs * v ^ cntBigD bs ≤ u ^ (rho+1) * v := by
    have hup := pow_le_pow_of_le_one hu hu1 hp
    by_cases he : cntBigD bs = 0
    · have aux : ∀ l : List Block, cntBigD l = 0 → (l.map Prod.fst).sum = plain l := by
        intro l
        induction l with
        | nil => simp [plain]
        | cons b bs ih =>
          simp only [cntBigD, List.map_cons, List.sum_cons, plain]
          intro h
          split_ifs at h with hb
          · rw [if_pos hb.2, hb.1, ih (by omega)]
          · omega
      rw [he,pow_zero,mul_one]
      rw [aux bs he] at hd
      exact le_trans (pow_le_pow_of_le_one hu hu1 hd)
        (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left huv (by positivity))
    · exact mul_le_mul hup (by simpa using pow_le_pow_of_le_one hv hv1 (show 1 ≤ cntBigD bs by omega))
        (by positivity) (by positivity)
  have hh := ratio_coreD k (k*u) u v (8*K*u*v) hk0 hk6 hA hu hu1 hv hv1 (by positivity) rfl hnum
    rho 0 R rho hR hrho le_rfl
  rw [pow_zero,mul_one] at hh
  have h := mul_le_mul_of_nonneg_right hh (pow_nonneg hk0 N)
  calc
    _ ≤ K * (k ^ (R+rho) * k ^ N * (u ^ (rho+1) * v)) :=
      mul_le_mul_of_nonneg_left (le_trans hprod (mul_le_mul hpow hx (by positivity) (by positivity))) hK
    _ ≤ _ := by
      rw [pow_succ u]
      linarith only [h]

/-- Count marks, at most one per plain stretch. -/
theorem marked (p : Pat) (D M : ℕ → Bool) (hm : ∀ j, M j = true → p.hv j = true)
    (hblock : ∀ i L, i+L ≤ 2047 → (∀ d, d < L → p.hv (i+d) = true) →
      ∀ d, d < L → M (i+d) = true →
      dposIn D L i = [] ∧ ∀ e, e < L → M (i+e) = true → d = e) :
    ∀ k m i, m ≤ k → i+m ≤ 2047 →
      (∑ d ∈ Finset.range m, if M (i+d) then 1 else 0) ≤ plain (blocksAuxD p D k m i) := by
  intro k
  induction k with
  | zero =>
    intro m i h _
    simp [show m = 0 by omega]
  | succ k ih =>
    intro m i h hi
    cases m with
    | zero => simp
    | succ m =>
      by_cases hv : p.hv i = true
      · set L := hrCap p (m+1) i with e
        have hp : 0 < L := (hrCap_pos_iff p m i).2 hv
        have hl : L ≤ m+1 := hrCap_le p _ _
        have hb : blocksAuxD p D (k+1) (m+1) i =
            (L, dposIn D L i) :: blocksAuxD p D k (m+1-L) (i+L) := by
          simp [blocksAuxD,hv,e]
        have hs := Finset.sum_range_add (fun d => if M (i+d) then 1 else 0) L (m+1-L)
        rw [show L+(m+1-L)=m+1 by omega] at hs
        rw [hb,plain,hs]
        apply Nat.add_le_add
        · by_cases hh : ∃ d, d < L ∧ M (i+d) = true
          · obtain ⟨d,hd,hdm⟩ := hh
            obtain ⟨hem,hu⟩ := hblock i L (by omega) (hrCap_spec p (m+1) i).1 d hd hdm
            rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)]
            · simp [hem,hdm]
            · intro x hx hne
              exact if_neg (fun h => hne (hu x (Finset.mem_range.mp hx) h).symm)
          · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun h => hh ⟨d,Finset.mem_range.mp hd,h⟩))]
            exact Nat.zero_le _
        · simpa only [Nat.add_assoc] using ih (m+1-L) (i+L) (by omega) (by omega)
      · have h0 : M i ≠ true := fun h => hv (hm _ h)
        have hs := Finset.sum_range_add (fun d => if M (i+d) then 1 else 0) 1 m
        rw [Nat.add_comm 1 m] at hs
        rw [hs, Finset.sum_range_one, Nat.add_zero, if_neg h0, zero_add]
        rw [show blocksAuxD p D (k+1) (m+1) i = blocksAuxD p D k m (i+1) by simp [blocksAuxD,hv]]
        simpa only [Nat.add_assoc] using ih m (i+1) (by omega) (by omega)

def Gap (H : Finset Coord) (v w : Coord) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n < (w-v).val ∧ v + (n : Coord) ∉ H

theorem gap_ne (H : Finset Coord) (c : Coord) (i L : ℕ) (hi : i+L ≤ 2047)
    (hv : ∀ d, d < L → c + ((i+d : ℕ) : Coord) ∈ H)
    (d e : ℕ) (he : e < L)
    (hg : Gap H (c + ((i+d : ℕ) : Coord)) (c + ((i+e : ℕ) : Coord))) : ¬d ≤ e := by
  intro h
  obtain ⟨n,_,hn,hout⟩ := hg
  rw [show c + ((i+e : ℕ) : Coord) - (c + ((i+d : ℕ) : Coord)) = ((e-d : ℕ) : Coord) by
    rw [Nat.cast_sub h]; push_cast; ring, ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at hn
  apply hout
  simpa only [Nat.cast_add,add_assoc] using hv (d+n) (by omega)


/-- A marked site is separated from all other marks and doubled positions,
either by distance or by a quiet site on each arc. -/
def Apart (H : Finset Coord) (v w : Coord) : Prop :=
  (∀ a b : ℕ, a ≤ 292 → b ≤ 292 → v + a ≠ w + b) ∨ (Gap H v w ∧ Gap H w v)

theorem marked_line (H Dset T : Finset Coord) (hH : 7*H.card < 2049)
    (hsub : T ⊆ H) (hdis : ∀ v ∈ T, v ∉ Dset)
    (hsep : ∀ v ∈ T, ∀ w ∈ T ∪ Dset, w ≠ v → Apart H v w)
    (cs : List Coord) (hcs : ∀ v ∈ cs, v ∉ H) (c : Coord)
    (h7 : c + ((2047 : ℕ) : Coord) ∉ H) (h8 : c + ((2048 : ℕ) : Coord) ∉ H) :
    T.card ≤ plain (blocksInD (linePatZ H cs c) (lineDbl Dset c) 2047 0) := by
  rw [← sum_ind_eq_card T c (fun h => h7 (hsub h)) (fun h => h8 (hsub h))]
  let M := fun j : ℕ => decide (c+(j : Coord) ∈ T)
  have hm : ∀ j, M j = true → (linePatZ H cs c).hv j = true := by
    intro j hj
    rw [linePatZ_hv_eq H cs hcs]
    exact decide_eq_true (hsub (of_decide_eq_true hj))
  suffices hb : ∀ i L, i+L ≤ 2047 → (∀ d, d < L → (linePatZ H cs c).hv (i+d) = true) →
      ∀ d, d < L → M (i+d) = true →
      dposIn (lineDbl Dset c) L i = [] ∧ ∀ e, e < L → M (i+e) = true → d = e by
    simpa only [M,Nat.zero_add,decide_eq_true_eq,blocksInD] using
      marked _ _ M hm hb 2047 2047 0 le_rfl (by omega)
  intro i L hi hv d hd hdm
  simp only [linePatZ_hv_eq H cs hcs,decide_eq_true_eq] at hv
  have hlen : L ≤ 292 := by
    let f := fun n : ℕ => if c + (n : Coord) ∈ H then 1 else 0
    have hs : ∑ n ∈ Finset.range 2047, f n = H.card := sum_ind_eq_card H c h7 h8
    rw [show 2047 = i+L+(2047-(i+L)) by omega,Finset.sum_range_add,Finset.sum_range_add f i L] at hs
    have h1 : ∑ n ∈ Finset.range L, f (i+n) = L := by
      rw [Finset.sum_congr rfl (show ∀ n ∈ Finset.range L, f (i+n) = 1 from
        fun n hn => if_pos (hv n (Finset.mem_range.mp hn)))]
      simp
    rw [h1] at hs
    omega
  have hdt : c + ((i+d : ℕ) : Coord) ∈ T := of_decide_eq_true hdm
  have hu : ∀ e, e < L → c + ((i+e : ℕ) : Coord) ∈ T ∪ Dset → d = e := by
    intro e he hem
    by_cases heq : c + ((i+e : ℕ) : Coord) = c + ((i+d : ℕ) : Coord)
    · have eq := congrArg ZMod.val (add_left_cancel heq)
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      omega
    rcases hsep _ hdt _ hem heq with hf | ⟨h1,h2⟩
    · exfalso
      apply hf e d (by omega) (by omega)
      push_cast
      ring
    · have := gap_ne H c i L hi hv d e he h1
      have := gap_ne H c i L hi hv e d hd h2
      omega
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    rw [mem_dposIn] at he
    simp only [lineDbl,decide_eq_true_eq] at he
    have := hu e he.1 (Finset.mem_union_right _ he.2.2)
    subst e
    exact hdis _ hdt he.2.2
  · exact fun e he hem => hu e he (Finset.mem_union_left _ (of_decide_eq_true hem))

theorem extra (H Dset Rt : Finset Coord) (hH : 7*H.card < 2049)
    (hsub : Rt ⊆ H) (hdis : ∀ v ∈ Rt, v ∉ Dset)
    (hsep : ∀ v ∈ Rt, ∀ w ∈ Rt ∪ Dset, w ≠ v → Gap H v w ∧ Gap H w v)
    (hw : ∃ w ∈ H, Far w (Rt ∪ Dset))
    (cs : List Coord) (hcs : ∀ v ∈ cs, v ∉ H) (c : Coord)
    (h7 : c + ((2047 : ℕ) : Coord) ∉ H) (h8 : c + ((2048 : ℕ) : Coord) ∉ H) :
    Rt.card+1 ≤ plain (blocksInD (linePatZ H cs c) (lineDbl Dset c) 2047 0) := by
  obtain ⟨w,hw,hf⟩ := hw
  have hn : w ∉ Rt ∪ Dset := fun h => hf _ h 0 0 (by omega) (by omega) rfl
  rw [← Finset.card_insert_of_notMem (show w ∉ Rt from fun h => hn (Finset.mem_union_left _ h))]
  refine marked_line H Dset (insert w Rt) hH (Finset.insert_subset hw hsub) ?_ ?_ cs hcs c h7 h8
  · simpa using And.intro (show w ∉ Dset from fun h => hn (Finset.mem_union_right _ h)) hdis
  · intro v hv z hz hne
    simp only [Finset.mem_union,Finset.mem_insert] at hz
    rcases Finset.mem_insert.mp hv with ev | hvR
    · subst v
      apply Or.inl
      apply hf
      rcases hz with (eq | h) | h
      · exact absurd eq hne
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    rcases hz with (eq | h) | h
    · subst z
      exact Or.inl (fun a b ha hb he => hf _ (Finset.mem_union_left _ hvR) b a hb ha he.symm)
    · exact Or.inr (hsep _ hvR _ (Finset.mem_union_left _ h) hne)
    · exact Or.inr (hsep _ hvR _ (Finset.mem_union_right _ h) hne)

theorem factor10 (b : Block) (hg : GoodBlk b) (hp : 1 ≤ b.1) :
    stretchFac certTblK4s10 b ≤ kapD10 ^ b.1 * (if b.2 = [] then 1.001 / kapD10 else 1) *
      (if plain1 b then 1 else 0.66) := by
  have h := stretchFac_le10 b hg hp
  by_cases hs : plain1 b
  · rw [if_pos hs] at h
    rw [if_pos hs,if_pos hs.2,mul_one]
    exact le_trans h (mul_le_mul_of_nonneg_left (by unfold kapD10; norm_num) (by unfold kapD10; positivity))
  rw [if_neg hs] at h ⊢
  by_cases he : b.2 = []
  · rw [if_pos he]
    obtain ⟨L,ds⟩ := b
    change ds = [] at he
    subst ds
    have hl : L ≠ 1 := fun e => hs ⟨e,rfl⟩
    change 1 ≤ L at hp
    obtain ⟨n,rfl⟩ : ∃ n, L = n+2 := ⟨L-2,by omega⟩
    simp only [stretchFac,stretchProdK4,K4s10_f_BK,blockProdK4_eq,pow_add]
    have hh := blockProdD_le10 (n+2) (by omega)
    rw [Nat.add_sub_cancel] at hh
    refine le_trans (mul_le_mul_of_nonneg_left hh (by norm_num)) ?_
    have hn : 0 ≤ kapD10 ^ n := by unfold kapD10; positivity
    unfold kapD10 at hn ⊢
    linarith only [hn]
  · rw [if_neg he,mul_one]
    exact le_trans h (mul_le_mul_of_nonneg_left (by unfold kapD10; norm_num) (by unfold kapD10; positivity))


theorem factor16 (b : Block) (hg : GoodBlk b) (hp : 1 ≤ b.1) :
    stretchFac certTblK4s16 b ≤ kapD16 ^ b.1 * (if b.2 = [] then 1.001 / kapD16 else 1) *
      (if plain1 b then 1 else 0.66) := by
  have h := stretchFac_le16 b hg hp
  by_cases hs : plain1 b
  · rw [if_pos hs] at h
    rw [if_pos hs,if_pos hs.2,mul_one]
    exact le_trans h (mul_le_mul_of_nonneg_left (by unfold kapD16; norm_num) (by unfold kapD16; positivity))
  rw [if_neg hs] at h ⊢
  by_cases he : b.2 = []
  · rw [if_pos he]
    obtain ⟨L,ds⟩ := b
    change ds = [] at he
    subst ds
    have hl : L ≠ 1 := fun e => hs ⟨e,rfl⟩
    change 1 ≤ L at hp
    obtain ⟨n,rfl⟩ : ∃ n, L = n+2 := ⟨L-2,by omega⟩
    simp only [stretchFac,stretchProdK4,K4s16_f_BK,blockProdK4_eq,pow_add]
    have hh := blockProdD_le16 (n+2) (by omega)
    rw [Nat.add_sub_cancel] at hh
    refine le_trans (mul_le_mul_of_nonneg_left hh (by norm_num)) ?_
    have hn : 0 ≤ kapD16 ^ n := by unfold kapD16; positivity
    unfold kapD16 at hn ⊢
    linarith only [hn]
  · rw [if_neg he,mul_one]
    exact le_trans h (mul_le_mul_of_nonneg_left (by unfold kapD16; norm_num) (by unfold kapD16; positivity))


theorem bound10 (bs : List Block) (hg : ∀ b ∈ bs, GoodBlk b) (hpos : ∀ b ∈ bs, 1 ≤ b.1)
    (N R rho : ℕ) (hcard : (bs.map Prod.fst).sum ≤ N + R + rho) (hR : 1 ≤ R)
    (hrho : rho ≤ 2) (hp : rho+1 ≤ plain bs) (hmin : rho+2 ≤ (bs.map Prod.fst).sum) :
    (1 + 3 / 1000000000 : ℚ) ^ 2047 * (500000697 / 500000000) *
      (bs.map (stretchFac certTblK4s10)).prod ≤ 9/80 * 6^R * kapD10^N := by
  have hB := pow_one_add_le (3 / 1000000000) (by norm_num) 2047 (by norm_num)
  have h0 : 0 ≤ (bs.map (stretchFac certTblK4s10)).prod := by
    apply list_prod_nonneg
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (le_trans zero_le_one (hf1_K4s10 _)) (stretchProdK4_nonneg _ hf1_K4s10 _ _)
  have hrat := ratio certTblK4s10 hf1_K4s10 kapD10 (1.001/kapD10) 0.66
    ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (500000697 / 500000000))
    (by unfold kapD10; norm_num) (by unfold kapD10; norm_num) (by unfold kapD10; norm_num)
    (by unfold kapD10; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold kapD10; norm_num) (by unfold kapD10; norm_num) bs
    (fun b hb => factor10 b (hg b hb) (hpos b hb)) N R rho hcard hR hrho hp
    (by unfold kapD10; norm_num) hmin
  exact le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by norm_num : (0:ℚ) ≤ 500000697 / 500000000)) h0) hrat

theorem cut10 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset Rt : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (hsub : Rt ⊆ H)
    (hRD : ∀ r ∈ Rt, r ∉ Dset) (hsep : ∀ v ∈ Rt, ∀ w ∈ Rt ∪ Dset, w ≠ v → Gap H v w ∧ Gap H w v)
    (hw : ∃ w ∈ H, Far w (Rt ∪ Dset)) (hmin : Rt.card+2 ≤ H.card) (hH : 7 * H.card < 2049) (N R : ℕ)
    (hcard : H.card ≤ N + R + Rt.card) (hR : 1 ≤ R) (hrho : Rt.card ≤ 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 132021973 / 25000000) (hdb : ∀ v ∈ Dset, act v ≤ 2640435429 / 250000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 4031 / 250000000) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 12 / 100 * 6 ^ R * kapD10 ^ N := by
  obtain ⟨c, h7, h8, -, -⟩ := exists_cut_K3 H hH
  refine ⟨c, ?_⟩
  have hX0 : (0 : ℚ) ≤ 6 ^ R * kapD10 ^ N := by unfold kapD10; positivity
  have hcut := cutB_le_K4Ds10 hact H Dset hDH hD2 hhv hdb hbg c h7 h8
  have hD : DblOk (linePatZ H [] c) (lineDbl Dset c) :=
    dblOk_line H Dset [] c (fun v hv => ⟨hDH v hv, List.not_mem_nil⟩) hD2
  have hq7 : (linePatZ H [] c).hv 2047 = false := by rw [linePatZ_hv_false]; exact Or.inl h7
  have hq8 : (linePatZ H [] c).hv 2048 = false := by rw [linePatZ_hv_false]; exact Or.inl h8
  have hPf0 := Pf_tyK4D_le' certTblK4s10 K4s10_f_one K4s10_f_Z _ _ hD hq7 hq8
  rw [K4s10_f_B,K4s10_f_Bp] at hPf0
  let bs := blocksInD (linePatZ H [] c) (lineDbl Dset c) 2047 0
  have hcs : ∀ v ∈ ([] : List Coord), v ∉ H := by simp
  have hs : (bs.map Prod.fst).sum = H.card := blocksInD_linePatZ_sum H Dset [] hcs c h7 h8
  have hp := extra H Dset Rt hH hsub hRD hsep hw [] hcs c h7 h8
  have hPf := le_trans hPf0 (bound10 bs (blocksAuxD_good _ _ hD 2047 2047 0)
    (blocksAuxD_pos (linePatZ H [] c) (lineDbl Dset c) 2047 2047 0) N R Rt.card
    (by rw [hs]; exact hcard) hR hrho hp (by rw [hs]; exact hmin))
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
  have hC : cutB (8628 / 100000) act c ≤ 9 / 80 * (6 ^ R * kapD10 ^ N) * (1 + (4031 / 250000000) * (116 / 10) * (100001 / 100000)) := by
    refine le_trans hcut (mul_le_mul ?_ hfront hfront0 (by positivity))
    rw [← mul_assoc]; exact hPf
  refine le_trans hC ?_
  linarith only [hX0]

theorem bound16 (bs : List Block) (hg : ∀ b ∈ bs, GoodBlk b) (hpos : ∀ b ∈ bs, 1 ≤ b.1)
    (N R rho : ℕ) (hcard : (bs.map Prod.fst).sum ≤ N + R + rho) (hR : 1 ≤ R)
    (hrho : rho ≤ 2) (hp : rho+1 ≤ plain bs) (hmin : rho+2 ≤ (bs.map Prod.fst).sum) :
    (1 + 3 / 1000000000 : ℚ) ^ 2047 * (50000001 / 50000000) *
      (bs.map (stretchFac certTblK4s16)).prod ≤ 9/80 * 6^R * kapD16^N := by
  have hB := pow_one_add_le (3 / 1000000000) (by norm_num) 2047 (by norm_num)
  have h0 : 0 ≤ (bs.map (stretchFac certTblK4s16)).prod := by
    apply list_prod_nonneg
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (le_trans zero_le_one (hf1_K4s16 _)) (stretchProdK4_nonneg _ hf1_K4s16 _ _)
  have hrat := ratio certTblK4s16 hf1_K4s16 kapD16 (1.001/kapD16) 0.66
    ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (50000001 / 50000000))
    (by unfold kapD16; norm_num) (by unfold kapD16; norm_num) (by unfold kapD16; norm_num)
    (by unfold kapD16; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold kapD16; norm_num) (by unfold kapD16; norm_num) bs
    (fun b hb => factor16 b (hg b hb) (hpos b hb)) N R rho hcard hR hrho hp
    (by unfold kapD16; norm_num) hmin
  exact le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by norm_num : (0:ℚ) ≤ 50000001 / 50000000)) h0) hrat

theorem cut16 {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v) (H Dset Rt : Finset (ZMod 2049))
    (hDH : ∀ v ∈ Dset, v ∈ H) (hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (hsub : Rt ⊆ H)
    (hRD : ∀ r ∈ Rt, r ∉ Dset) (hsep : ∀ v ∈ Rt, ∀ w ∈ Rt ∪ Dset, w ≠ v → Gap H v w ∧ Gap H w v)
    (hw : ∃ w ∈ H, Far w (Rt ∪ Dset)) (hmin : Rt.card+2 ≤ H.card) (hH : 7 * H.card < 2049) (N R : ℕ)
    (hcard : H.card ≤ N + R + Rt.card) (hR : 1 ≤ R) (hrho : Rt.card ≤ 2)
    (hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ 22925147 / 5000000) (hdb : ∀ v ∈ Dset, act v ≤ 45850293 / 5000000)
    (hbg : ∀ v, v ∉ H → act v ≤ 1 / 5000000) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 12 / 100 * 6 ^ R * kapD16 ^ N := by
  obtain ⟨c, h7, h8, -, -⟩ := exists_cut_K3 H hH
  refine ⟨c, ?_⟩
  have hX0 : (0 : ℚ) ≤ 6 ^ R * kapD16 ^ N := by unfold kapD16; positivity
  have hcut := cutB_le_K4Ds16 hact H Dset hDH hD2 hhv hdb hbg c h7 h8
  have hD : DblOk (linePatZ H [] c) (lineDbl Dset c) :=
    dblOk_line H Dset [] c (fun v hv => ⟨hDH v hv, List.not_mem_nil⟩) hD2
  have hq7 : (linePatZ H [] c).hv 2047 = false := by rw [linePatZ_hv_false]; exact Or.inl h7
  have hq8 : (linePatZ H [] c).hv 2048 = false := by rw [linePatZ_hv_false]; exact Or.inl h8
  have hPf0 := Pf_tyK4D_le' certTblK4s16 K4s16_f_one K4s16_f_Z _ _ hD hq7 hq8
  rw [K4s16_f_B,K4s16_f_Bp] at hPf0
  let bs := blocksInD (linePatZ H [] c) (lineDbl Dset c) 2047 0
  have hcs : ∀ v ∈ ([] : List Coord), v ∉ H := by simp
  have hs : (bs.map Prod.fst).sum = H.card := blocksInD_linePatZ_sum H Dset [] hcs c h7 h8
  have hp := extra H Dset Rt hH hsub hRD hsep hw [] hcs c h7 h8
  have hPf := le_trans hPf0 (bound16 bs (blocksAuxD_good _ _ hD 2047 2047 0)
    (blocksAuxD_pos (linePatZ H [] c) (lineDbl Dset c) 2047 2047 0) N R Rt.card
    (by rw [hs]; exact hcard) hR hrho hp (by rw [hs]; exact hmin))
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
  have hC : cutB (8628 / 100000) act c ≤ 9 / 80 * (6 ^ R * kapD16 ^ N) * (1 + (1 / 5000000) * (116 / 10) * (100001 / 100000)) := by
    refine le_trans hcut (mul_le_mul ?_ hfront hfront0 (by positivity))
    rw [← mul_assoc]; exact hPf
  refine le_trans hC ?_
  linarith only [hX0]

/-- The separation condition for touching rows. Isolated rows imply it via core_of_isolated. -/
def Core (rootKid S : Finset Site) : Prop :=
  S.Nonempty ∧ ¬ IsFull S ∧
    (∀ r ∈ rootKid, r ∉ kids S → ∀ r' ∈ rootKid, cc r' ≠ cc r →
      (∃ k : ℕ, 0 < k ∧ k < (cc r' - cc r).val ∧ ∀ z ∈ kids S ∪ rootKid, cc z ≠ cc r + (k : Coord)) ∧
      (∃ k : ℕ, 0 < k ∧ k < (cc r - cc r').val ∧ ∀ z ∈ kids S ∪ rootKid, cc z ≠ cc r' + (k : Coord))) ∧
    (∀ r ∈ rootKid ∩ kids S, ∀ r' ∈ rootKid ∩ kids S, cc r = cc r' ∨ cc r' = cc r + 2 ∨ cc r = cc r' + 2) ∧
    7 * (kids S ∪ rootKid).card < 2049

def Witness (rootKid S : Finset Site) : Prop :=
  ∃ z ∈ kids S ∪ rootKid, Far (cc z) (rootKid.image cc)

theorem witness_of_heavy {rootKid S : Finset Site} (r c1 c2 c3 c4 : Coord)
    (hc1 : c1 = r + 1023) (hc2 : c2 = r + 1024) (hc3 : c3 = r + 1025) (hc4 : c4 = r + 1026)
    (hroot : ∀ z ∈ rootKid, cc z = r + 2 ∨ cc z = r + 4 ∨ cc z = r + 6)
    (heavy : ¬ ∀ z ∈ kids S ∪ rootKid, cc z ≠ c1 ∧ cc z ≠ c2 ∧ cc z ≠ c3 ∧ cc z ≠ c4 ∧
      cc z ≠ c1 - 1 ∧ cc z ≠ c2 - 1 ∧ cc z ≠ c3 - 1 ∧ cc z ≠ c4 - 1) : Witness rootKid S := by
  subst c1 c2 c3 c4
  by_contra h
  apply heavy
  intro z hz
  have he : ∀ x : ℕ, 1022 ≤ x → x ≤ 1026 → cc z ≠ r + (x : Coord) := by
    intro x hx hx' e
    apply h
    refine ⟨z,hz,?_⟩
    intro v hv a b ha hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    rw [e]
    rcases hroot y hy with eq | eq | eq
    · rw [eq]; exact far_offsets r x 2 ⟨hx,hx'⟩ (by omega) a b ha hb
    · rw [eq]; exact far_offsets r x 4 ⟨hx,hx'⟩ (by omega) a b ha hb
    · rw [eq]; exact far_offsets r x 6 ⟨hx,hx'⟩ (by omega) a b ha hb
  refine ⟨he 1023 (by omega) (by omega),he 1024 (by omega) (by omega),he 1025 (by omega) (by omega),
    he 1026 (by omega) (by omega),?_,?_,?_,?_⟩
  · convert he 1022 (by omega) (by omega) using 2; push_cast; ring
  · convert he 1023 (by omega) (by omega) using 2; push_cast; ring
  · convert he 1024 (by omega) (by omega) using 2; push_cast; ring
  · convert he 1025 (by omega) (by omega) using 2; push_cast; ring


theorem core_of_isolated {rootKid S : Finset Site} (h : Stage2core rootKid S) :
    Core rootKid S := by
  obtain ⟨hne,hfull,hiso,hd,hH⟩ := h
  refine ⟨hne,hfull,?_,hd,hH⟩
  intro v hv hvk w hw hne'
  have hneigh := hiso v hv hvk w (Finset.mem_union_right _ hw)
  have hdiff : 1 < (cc w - cc v).val := by
    by_contra h
    have eq := ZMod.natCast_zmod_val (cc w - cc v)
    rcases (show (cc w - cc v).val = 0 ∨ (cc w - cc v).val = 1 by omega) with e | e
    · rw [e,Nat.cast_zero] at eq; exact hne' (sub_eq_zero.mp eq.symm)
    · rw [e,Nat.cast_one] at eq
      exact hneigh.1 (by linear_combination -eq)
  let n := (cc v - cc w).val
  have hn : 1 < n := by
    by_contra h
    have eq : (n : Coord) = cc v - cc w := ZMod.natCast_zmod_val _
    rcases (show n = 0 ∨ n = 1 by omega) with e | e
    · rw [e,Nat.cast_zero] at eq; exact hne' (sub_eq_zero.mp eq.symm).symm
    · rw [e,Nat.cast_one] at eq
      exact hneigh.2 (by linear_combination eq)
  refine ⟨⟨1,by omega,hdiff,fun z hz => by simpa using (hiso v hv hvk z hz).1⟩,
    ⟨n-1,by omega,show n-1 < n by omega,?_⟩⟩
  intro z hz
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,show (n : Coord) = cc v - cc w from ZMod.natCast_zmod_val _,
    show cc w + (cc v - cc w - 1) = cc v - 1 by ring]
  exact (hiso v hv hvk z hz).2


theorem slice_cut (k aK aD aB : ℚ) (S : Finset Site) (rootKid : Finset Site) (hrk : rootKid.card ≤ 2)
    (h2 : Core rootKid S) (hw : Witness rootKid S) (l : List ℕ) (hl : runsOf S = some l) {act : ZMod 2049 → ℚ}
    (hhv : ∀ z ∈ kids S ∪ rootKid, z ∉ rootKid ∩ kids S → act (cc z) ≤ aK)
    (hdb : ∀ z ∈ rootKid ∩ kids S, act (cc z) ≤ aD)
    (hbg : ∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → act v ≤ aB)
    (hline : ∀ (H Dset Rt : Finset (ZMod 2049))
    (_hDH : ∀ v ∈ Dset, v ∈ H) (_hD2 : ∀ v ∈ Dset, ∀ v' ∈ Dset, v = v' ∨ v' = v + 2 ∨ v = v' + 2) (_hsub : Rt ⊆ H)
    (_hRD : ∀ r ∈ Rt, r ∉ Dset) (_hsep : ∀ v ∈ Rt, ∀ w ∈ Rt ∪ Dset, w ≠ v → Gap H v w ∧ Gap H w v)
    (_hw : ∃ w ∈ H, Far w (Rt ∪ Dset)) (_hmin : Rt.card+2 ≤ H.card) (_hH : 7 * H.card < 2049) (N R : ℕ)
    (_hcard : H.card ≤ N + R + Rt.card) (_hR : 1 ≤ R) (_hrho : Rt.card ≤ 2)
    (_hhv : ∀ v ∈ H, v ∉ Dset → act v ≤ aK) (_hdb : ∀ v ∈ Dset, act v ≤ aD)
    (_hbg : ∀ v, v ∉ H → act v ≤ aB),
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 12 / 100 * 6 ^ R * k ^ N) :
    ∃ c : ZMod 2049, cutB (8628 / 100000) act c ≤ 12 / 100 * 6 ^ l.length * k ^ l.sum := by
  classical
  obtain ⟨hne, hfull, hiso, hD2, hH⟩ := h2
  have hinj : Function.Injective cc := fun _ _ h => cc_inj h
  set H := (kids S ∪ rootKid).image cc with hHdef
  set Dset := (rootKid ∩ kids S).image cc with hDdef
  set Rt := (rootKid \ kids S).image cc with hRdef
  have hcardH : H.card = (kids S ∪ rootKid).card := Finset.card_image_of_injective _ hinj
  have hcardRt : Rt.card = (rootKid \ kids S).card := Finset.card_image_of_injective _ hinj
  have hunion : (rootKid \ kids S).card + (kids S).card = (kids S ∪ rootKid).card := by
    rw [Finset.card_sdiff_add_card, Finset.union_comm]
  have hroot : ∀ v ∈ Rt ∪ Dset, ∃ z ∈ rootKid, cc z = v := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact ⟨z,(Finset.mem_sdiff.mp hz).1,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact ⟨z,(Finset.mem_inter.mp hz).1,rfl⟩
  refine hline H Dset Rt ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hcardH]; exact hH) l.sum l.length ?_
    (one_le_runs_length hne hfull hl) ?_ ?_ ?_ ?_
  · intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_inter] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · intro v hv v' hv'
    rw [hDdef, Finset.mem_image] at hv hv'
    obtain ⟨z, hz, rfl⟩ := hv
    obtain ⟨z', hz', rfl⟩ := hv'
    exact hD2 z hz z' hz'
  · intro v hv
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [Finset.mem_sdiff] at hz
    exact Finset.mem_image.2 ⟨z, Finset.mem_union_right _ hz.1, rfl⟩
  · intro v hv hmem
    rw [hRdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [hDdef, Finset.mem_image] at hmem
    obtain ⟨z', hz', he⟩ := hmem
    have := cc_inj he
    subst this
    rw [Finset.mem_sdiff] at hz
    rw [Finset.mem_inter] at hz'
    exact hz.2 hz'.2
  · intro r' hr'
    rw [hRdef, Finset.mem_image] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    rw [Finset.mem_sdiff] at hr
    intro w hw' hne'
    obtain ⟨z,hz,rfl⟩ := hroot _ hw'
    obtain ⟨⟨a,ha,ha',ha0⟩,⟨b,hb,hb',hb0⟩⟩ := hiso r hr.1 hr.2 z hz hne'
    refine ⟨⟨a,ha,ha',?_⟩,⟨b,hb,hb',?_⟩⟩
    · intro hm
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
      exact ha0 y hy he
    · intro hm
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
      exact hb0 y hy he
  · obtain ⟨z,hz,hf⟩ := hw
    refine ⟨cc z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    intro w hw'
    exact hf w (Finset.mem_image.mpr (hroot _ hw'))
  · rw [hcardH,hcardRt]
    have := two_le_kids_card hne
    omega
  · rw [hcardH, hcardRt, runsOf_sum hfull hl]
    have := kids_card_le_runs hfull hl
    omega
  · rw [hcardRt]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) hrk
  · intro v hv hnd
    rw [hHdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    apply hhv z hz
    intro hmem
    exact hnd (Finset.mem_image.2 ⟨z, hmem, rfl⟩)
  · intro v hv
    rw [hDdef, Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact hdb z hz
  · intro v hv
    apply hbg
    intro z hz hzv
    exact hv (Finset.mem_image.2 ⟨z, hz, hzv⟩)

end HeavyWindow

/-- Option A pays for an uncredited window when a heavy site is far from all root kids. -/
theorem hcert_stage2_heavy_s10 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : HeavyWindow.Core rootKid S) (hw : HeavyWindow.Witness rootKid S) (hmeet : ¬ Meet S {c1, c2, c3, c4}) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := by
  have hkt2 : 2 * kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((2640435429 / 250000000 : ℚ) : ℝ) := by
    have h1 : ((2640435429 / 250000000 : ℚ) : ℝ) = 2 * ((132021973 / 25000000 : ℚ) : ℝ) - ((4031 / 250000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, hcut⟩ := HeavyWindow.slice_cut kapD10 (132021973 / 25000000) (2640435429 / 250000000) (4031 / 250000000)
    S rootKid hrk h2 hw l hl hhv hdb hbg (HeavyWindow.cut10 (hact S))
  refine ⟨c, 0, [2047], tot_single, ?_⟩
  have hk0 : (0 : ℝ) ≤ ((kapK10 : ℚ) : ℝ) := by unfold kapK10; push_cast; norm_num
  have hsplit : (1 : ℝ) ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) := by
    exact_mod_cast one_le_splitE_single (by norm_num) (fun i => hact ∅ _)
  have hpot : slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l = ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := by
    unfold slicePot
    rw [listPot_eq_pow, xiW,xiInd,if_neg hmeet,pow_zero]
    push_cast; ring
  have hX0 : (0 : ℚ) ≤ 6 ^ l.length * kapK10 ^ l.sum := by unfold kapK10; positivity
  have hcutQ : 6 * cutB (8628 / 100000) (actQ S) c ≤ (6 ^ l.length * kapK10 ^ l.sum) := by
    rw [kapD10_eq] at hcut
    linarith only [hX0,hcut]
  have hcutR : 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) ≤ ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := by
    exact_mod_cast hcutQ
  have hsp0 : 0 ≤ slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l :=
    slicePot_nonneg (by norm_num) hk0 (by norm_num) S _ l
  calc min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c)
      ≤ 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) := min_le_left _ _
    _ ≤ ((6 ^ l.length * kapK10 ^ l.sum : ℚ) : ℝ) := hcutR
    _ = slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := hpot.symm
    _ = 1 * slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := (one_mul _).symm
    _ ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK10 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := mul_le_mul_of_nonneg_right hsplit hsp0

/-- Option A pays for an uncredited window when a heavy site is far from all root kids. -/
theorem hcert_stage2_heavy_s16 {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site} (hrk : rootKid.card ≤ 2)
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (c1 c2 c3 c4 : ZMod 2049) (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l)
    (h2 : HeavyWindow.Core rootKid S) (hw : HeavyWindow.Witness rootKid S) (hmeet : ¬ Meet S {c1, c2, c3, c4}) :
    ∃ (c c0 : ZMod 2049) (ms : List ℕ), tot ms = 2048 ∧
      min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c) ≤
        ((splitE (8628 / 100000) (fun k => actQ ∅ (c0 + (k : ZMod 2049))) ms 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := by
  have hkt2 : 2 * kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((45850293 / 5000000 : ℚ) : ℝ) := by
    have h1 : ((45850293 / 5000000 : ℚ) : ℝ) = 2 * ((22925147 / 5000000 : ℚ) : ℝ) - ((1 / 5000000 : ℚ) : ℝ) := by
      push_cast; norm_num
    rw [h1]; linarith
  obtain ⟨hhv, hdb, hbg⟩ := act_bounds_of_siteAct2 (hA S) _ _ _ hbg0 hkt hkt2
  obtain ⟨c, hcut⟩ := HeavyWindow.slice_cut kapD16 (22925147 / 5000000) (45850293 / 5000000) (1 / 5000000)
    S rootKid hrk h2 hw l hl hhv hdb hbg (HeavyWindow.cut16 (hact S))
  refine ⟨c, 0, [2047], tot_single, ?_⟩
  have hk0 : (0 : ℝ) ≤ ((kapK16 : ℚ) : ℝ) := by unfold kapK16; push_cast; norm_num
  have hsplit : (1 : ℝ) ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) := by
    exact_mod_cast one_le_splitE_single (by norm_num) (fun i => hact ∅ _)
  have hpot : slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l = ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := by
    unfold slicePot
    rw [listPot_eq_pow, xiW,xiInd,if_neg hmeet,pow_zero]
    push_cast; ring
  have hX0 : (0 : ℚ) ≤ 6 ^ l.length * kapK16 ^ l.sum := by unfold kapK16; positivity
  have hcutQ : 6 * cutB (8628 / 100000) (actQ S) c ≤ (6 ^ l.length * kapK16 ^ l.sum) := by
    rw [kapD16_eq] at hcut
    linarith only [hX0,hcut]
  have hcutR : 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) ≤ ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := by
    exact_mod_cast hcutQ
  have hsp0 : 0 ≤ slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l :=
    slicePot_nonneg (by norm_num) hk0 (by norm_num) S _ l
  calc min (6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ)) (formB (8628 / 100000) 6 (actQ S) c1 c2 c3 c4 c)
      ≤ 6 * ((cutB (8628 / 100000) (actQ S) c : ℚ) : ℝ) := min_le_left _ _
    _ ≤ ((6 ^ l.length * kapK16 ^ l.sum : ℚ) : ℝ) := hcutR
    _ = slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := hpot.symm
    _ = 1 * slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := (one_mul _).symm
    _ ≤ ((splitE (8628 / 100000) (fun k => actQ ∅ (0 + (k : ZMod 2049))) [2047] 0 : ℚ) : ℝ) *
          slicePot 6 ((kapK16 : ℚ) : ℝ) 6 S {c1, c2, c3, c4} l := mul_le_mul_of_nonneg_right hsplit hsp0


#print axioms hcert_stage2_heavy_s10
#print axioms hcert_stage2_heavy_s16
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
