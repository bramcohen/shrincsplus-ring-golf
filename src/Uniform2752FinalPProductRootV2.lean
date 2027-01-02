import Uniform2752FinalPCoreQuotaV2
import Uniform2752FinalPProductCellCommon
import Uniform2752FinalPFeeShare
import Uniform2752FinalPHfeeExpand

/-!
Statement and proofs; built by the lead before landing.

Statement first. Root-fiber law, depth-four share normalization, zero-share vanishing,
binomial fiber cardinality, fiber fee identity, and cell-level `hfeeAt` for the
version-2 Product carrier `(Reentry.CProd k q, Reentry.nuWtProd, Reentry.ZProd)` of
`Uniform2752FinalPCoreQuotaV2`:
* `ZProd_nonneg`: `0 ≤ Reentry.ZProd k q c` for all `k, q, c`;
* `sum_prodSiteShare_le_one` and `prodSiteShare_le_one`:
  `∑ s₀, Reentry.prodSiteShare k a s₀ ≤ 1` and `Reentry.prodSiteShare k a s₀ ≤ 1`;
* `nuLawProd`: unconditional `RateAudit.Law (Reentry.CProd k q)` with weights
  `Reentry.nuWtProd k q k'`;
* `prodSiteShare_eq_zero_of_rootHits_zero` and `siteRawScore_eq_zero_of_prodSiteShare_zero`:
  exact root-occupancy / zero-share implication at `t = 0`;
* `rootFiber_card_eq`, `rootFiber_card_pos`, and `rootFiber_card_div_bucket`:
  `((Reentry.rootFiber k q (j.val + 1)).card : ℚ) / (Fintype.card (Batch.Bucket q) : ℚ) =
   CellCommon.wRoot (Event.width k) q j`;
* `fee1_nuLawProd_eq` and `ev_nuLawProd_ZProd_eq`: exact fiber-mean reductions of `fee1`
  at threshold `θ ≥ 0` and of `Law.ev` at `θ = 0`;
* `hfeeAt_prod`:
  `Reentry.rd k i (Reentry.ordFeeAt θ) ≤ ∑ j : Fin (i.val + 1),
     CellCommon.wRoot (Event.width k) (i.val + 1) j *
       Reentry.fee1 (nuLawProd k (i.val + 1) (j.val + 1)) (Reentry.ZProd k (i.val + 1)) θ`
  for all `k : Fin 3`, `i : Fin 28`, and `θ ≥ 0`.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product

open Finset
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open scoped Classical BigOperators
noncomputable section

/-! ### Nonnegativity of `sigma0`, `omega4`, `prodSiteShare`, `siteRawScore`, and `ZProd` -/

theorem sigma0_nonneg_root (c : ℕ) : 0 ≤ Reentry.sigma0 c := by
  unfold Reentry.sigma0
  split_ifs
  · exact le_rfl
  · norm_num
  · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)

theorem omega4_nonneg_root (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (s₀ : Fin (Event.width k)) (b₄ : Reentry.Bits 4) :
    0 ≤ Reentry.omega4 k a s₀ b₄ :=
  mul_nonneg (Nat.cast_nonneg _) (sigma0_nonneg_root _)

theorem prodSiteShare_nonneg_root (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (s₀ : Fin (Event.width k)) :
    0 ≤ Reentry.prodSiteShare k a s₀ :=
  mul_nonneg
    (div_nonneg (by norm_num)
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
    (Finset.sum_nonneg fun b₄ _ => omega4_nonneg_root k a s₀ b₄)

theorem siteRawScore_nonneg_root (k : Fin 3) {q : ℕ}
    (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) :
    0 ≤ Reentry.siteRawScore k s₀ a :=
  mul_nonneg (div_nonneg (Load.capPos k) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun z _ => CellCommon.atCore_nonneg k a z)

/-- Nonnegativity `0 ≤ Reentry.ZProd k q c` across the entire carrier `Reentry.CProd k q`. -/
theorem ZProd_nonneg_root (k : Fin 3) (q : ℕ) (c : Reentry.CProd k q) :
    0 ≤ Reentry.ZProd k q c := by
  cases c with
  | none => exact le_rfl
  | some p =>
      unfold Reentry.ZProd
      dsimp only
      split_ifs with h0
      · exact le_rfl
      · exact div_nonneg (siteRawScore_nonneg_root k p.1 p.2)
          (prodSiteShare_nonneg_root k _ p.1)

/-! ### Depth-4 Prefix Partition and `∑ s₀, prodSiteShare ≤ 1` -/

/-- Depth-4 prefix `(x.1, x.2[0..3])` of a core `x : Reentry.Core k`. -/
def corePrefix4 (k : Fin 3) (x : Reentry.Core k) : Reentry.Prefix4 k :=
  (x.1, fun i : Fin 4 => x.2 ⟨i.val, lt_trans i.isLt (by norm_num)⟩)

private theorem read_routeOf_zero_four (k : Fin 3) (x : Reentry.Core k) :
    Reentry.read (Reentry.routeOf k x) 0 4 = (corePrefix4 k x).2 := by
  funext i
  unfold Reentry.read Reentry.routeOf corePrefix4
  dsimp only
  have hi : 0 + i.val < 44 := by have := i.isLt; omega
  rw [dif_pos hi]
  exact congrArg x.2 (Fin.ext (Nat.zero_add _))

private theorem routeOf_site4_val (k : Fin 3) (x : Reentry.Core k) :
    ((Reentry.routeOf k x).site 4).val =
      x.1.val * 16 + Reentry.encode 4 (corePrefix4 k x).2 := by
  have hp := Reentry.position (Reentry.routeOf k x) 0 4
  rw [Nat.zero_add, (Reentry.canonical k).1 x, read_routeOf_zero_four] at hp
  have hx64 : x.1.val < 64 := lt_of_lt_of_le x.1.isLt (Event.limits k).2
  have he16 : Reentry.encode 4 (corePrefix4 k x).2 < 2 ^ 4 := Reentry.small 4 _
  rw [hp, show (2 : ℕ) ^ 4 = 16 by norm_num]
  exact Nat.mod_eq_of_lt (by omega)

private theorem prefixCursor4_snd_val (k : Fin 3) (s₀ : Fin (Event.width k))
    (b₄ : Reentry.Bits 4) :
    ((Reentry.prefixCursor4 k s₀ b₄).2).val =
      s₀.val * 16 + Reentry.encode 4 b₄ := by
  let v : Word44 :=
    (⟨s₀.val, lt_of_lt_of_le s₀.isLt ((Event.limits k).2.trans (by norm_num))⟩,
      fun i => if h : i.val < 4 then b₄ ⟨i.val, h⟩ else false)
  have hc : (Reentry.prefixCursor4 k s₀ b₄).2 = (Contacts.fromRoute v).site 4 := rfl
  have hread : Reentry.read (Contacts.fromRoute v) 0 4 = b₄ := by
    funext i
    unfold Reentry.read Contacts.fromRoute
    dsimp only [v]
    have hi44 : 0 + i.val < 44 := by have := i.isLt; omega
    have hi4 : 0 + i.val < 4 := by have := i.isLt; omega
    rw [dif_pos hi44, dif_pos hi4]
    exact congrArg b₄ (Fin.ext (Nat.zero_add _))
  have hp := Reentry.position (Contacts.fromRoute v) 0 4
  have hs0 : ((Contacts.fromRoute v).site 0).val = s₀.val := rfl
  rw [Nat.zero_add, hs0, hread] at hp
  have hx64 : s₀.val < 64 := lt_of_lt_of_le s₀.isLt (Event.limits k).2
  have he16 : Reentry.encode 4 b₄ < 2 ^ 4 := Reentry.small 4 b₄
  rw [hc, hp, show (2 : ℕ) ^ 4 = 16 by norm_num]
  exact Nat.mod_eq_of_lt (by omega)

theorem routeOf_site4_eq_prefixCursor4_iff (k : Fin 3) (x : Reentry.Core k)
    (s₀ : Fin (Event.width k)) (b₄ : Reentry.Bits 4) :
    (Reentry.routeOf k x).site 4 = (Reentry.prefixCursor4 k s₀ b₄).2 ↔
      corePrefix4 k x = (s₀, b₄) := by
  rw [Fin.ext_iff, routeOf_site4_val, prefixCursor4_snd_val]
  have he1 : Reentry.encode 4 (corePrefix4 k x).2 < 16 := by
    have h := Reentry.small 4 (corePrefix4 k x).2
    omega
  have he2 : Reentry.encode 4 b₄ < 16 := by
    have h := Reentry.small 4 b₄
    omega
  constructor
  · intro h
    have hx : x.1.val = s₀.val := by omega
    have hen : Reentry.encode 4 (corePrefix4 k x).2 = Reentry.encode 4 b₄ := by omega
    exact Prod.ext (Fin.ext hx) (Reentry.faithful 4 hen)
  · intro h
    have hx : x.1 = s₀ := congrArg Prod.fst h
    have hb : (corePrefix4 k x).2 = b₄ := congrArg Prod.snd h
    rw [hx, hb]

theorem depth4Count_eq_sum (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (s₀ : Fin (Event.width k)) (b₄ : Reentry.Bits 4) :
    Reentry.depth4Count k a s₀ b₄ =
      ∑ h : Fin q, if corePrefix4 k (a h) = (s₀, b₄) then 1 else 0 := by
  unfold Reentry.depth4Count Tapes.count
  refine Finset.sum_congr rfl fun h _ => ?_
  have hc1 : (Reentry.prefixCursor4 k s₀ b₄).1 = 4 := rfl
  have hpos : (Reentry.paths (Reentry.routeOf k ∘ a)).pos h 4 =
      (Reentry.routeOf k (a h)).site 4 := rfl
  rw [hc1, hpos]
  by_cases he : corePrefix4 k (a h) = (s₀, b₄)
  · rw [if_pos ((routeOf_site4_eq_prefixCursor4_iff k (a h) s₀ b₄).mpr he), if_pos he]
  · rw [if_neg (mt (routeOf_site4_eq_prefixCursor4_iff k (a h) s₀ b₄).mp he), if_neg he]

private theorem sum_eq_single_of_mem {α : Type} [DecidableEq α] {β : Type} [AddCommMonoid β]
    (s : Finset α) {a : α} (ha : a ∈ s) (f : α → β) :
    (∑ x ∈ s, if x = a then f x else 0) = f a := by
  rw [Finset.sum_eq_single a (fun x _ hne => if_neg hne) (fun hna => (hna ha).elim), if_pos rfl]

theorem sum_depth4Count_eq (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k) :
    ∑ p : Reentry.Prefix4 k, Reentry.depth4Count k a p.1 p.2 = q := by
  simp_rw [depth4Count_eq_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ h : Fin q,
      (∑ p : Reentry.Prefix4 k, if corePrefix4 k (a h) = (p.1, p.2) then (1 : ℕ) else 0) = 1 := by
    intro h
    have heq : (∑ p : Reentry.Prefix4 k,
        if corePrefix4 k (a h) = (p.1, p.2) then (1 : ℕ) else 0) =
        ∑ p : Reentry.Prefix4 k, if p = corePrefix4 k (a h) then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p = corePrefix4 k (a h)
      · rw [if_pos hp.symm, if_pos hp]
      · rw [if_neg (fun h' => hp h'.symm), if_neg hp]
    rw [heq]
    exact sum_eq_single_of_mem Finset.univ (Finset.mem_univ _) (fun _ => (1 : ℕ))
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]

private theorem sixteen_mul_sigma0_le (c : ℕ) :
    16 * ((c : ℚ) * Reentry.sigma0 c) ≤ (c : ℚ) + 30 * (if 2 ≤ c then (1 : ℚ) else 0) := by
  rcases c with _ | _ | c
  · unfold Reentry.sigma0
    norm_num
  · unfold Reentry.sigma0
    norm_num
  · have hc2 : 2 ≤ c + 2 := by omega
    have hne : ((c + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show c + 2 ≠ 0 by omega)
    have hs : Reentry.sigma0 (c + 2) = 2 / ((c + 2 : ℕ) : ℚ) := by
      unfold Reentry.sigma0
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hs, if_pos hc2, mul_div_cancel₀ _ hne]
    have hge : (2 : ℚ) ≤ ((c + 2 : ℕ) : ℚ) := by exact_mod_cast hc2
    linarith

/-- Total two-stage root-site threshold share across all `s₀ : Fin (Event.width k)` is `≤ 1`. -/
theorem sum_prodSiteShare_le_one (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k) :
    ∑ s₀ : Fin (Event.width k), Reentry.prodSiteShare k a s₀ ≤ 1 := by
  unfold Reentry.prodSiteShare
  rw [← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hzero : ∀ s₀ : Fin (Event.width k), ∀ b₄ : Reentry.Bits 4,
        Reentry.omega4 k a s₀ b₄ = 0 := by
      intro s₀ b₄
      unfold Reentry.omega4
      have hd : Reentry.depth4Count k a s₀ b₄ = 0 := by
        rw [depth4Count_eq_sum]
        exact Finset.sum_eq_zero fun h _ => Fin.elim0 h
      simp [hd]
    have hS : (∑ x : Fin (Event.width k), ∑ b₄ : Reentry.Bits 4, Reentry.omega4 k a x b₄) = 0 :=
      Finset.sum_eq_zero fun s₀ _ => Finset.sum_eq_zero fun b₄ _ => hzero s₀ b₄
    rw [hS, mul_zero]
    norm_num
  · have hsum_omega :
        16 * (∑ s₀ : Fin (Event.width k), ∑ b₄ : Reentry.Bits 4, Reentry.omega4 k a s₀ b₄) ≤
          (q : ℚ) + 30 * (Reentry.tau4 k a : ℚ) := by
      rw [← Fintype.sum_prod_type (fun p : Reentry.Prefix4 k => Reentry.omega4 k a p.1 p.2),
        Finset.mul_sum]
      have hpt : ∑ p : Reentry.Prefix4 k, 16 * Reentry.omega4 k a p.1 p.2 ≤
          ∑ p : Reentry.Prefix4 k,
            ((Reentry.depth4Count k a p.1 p.2 : ℚ) +
              30 * (if 2 ≤ Reentry.depth4Count k a p.1 p.2 then (1 : ℚ) else 0)) :=
        Finset.sum_le_sum fun p _ => sixteen_mul_sigma0_le (Reentry.depth4Count k a p.1 p.2)
      refine hpt.trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hq_eq : (∑ p : Reentry.Prefix4 k, (Reentry.depth4Count k a p.1 p.2 : ℚ)) = (q : ℚ) := by
        rw [← Nat.cast_sum, sum_depth4Count_eq]
      have htau_eq :
          (∑ p : Reentry.Prefix4 k,
            if 2 ≤ Reentry.depth4Count k a p.1 p.2 then (1 : ℚ) else 0) =
            (Reentry.tau4 k a : ℚ) := by
        unfold Reentry.tau4
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hq_eq, htau_eq]
    have hDpos : (0 : ℚ) < (q : ℚ) + 30 * (Reentry.tau4 k a : ℚ) :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hq)
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hrew : (16 / ((q : ℚ) + 30 * (Reentry.tau4 k a : ℚ))) *
        (∑ x : Fin (Event.width k), ∑ b₄ : Reentry.Bits 4, Reentry.omega4 k a x b₄) =
        (16 * (∑ x : Fin (Event.width k), ∑ b₄ : Reentry.Bits 4, Reentry.omega4 k a x b₄)) /
          ((q : ℚ) + 30 * (Reentry.tau4 k a : ℚ)) := by
      ring
    rw [hrew]
    exact (div_le_one hDpos).mpr hsum_omega

theorem prodSiteShare_le_one (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (s₀ : Fin (Event.width k)) :
    Reentry.prodSiteShare k a s₀ ≤ 1 :=
  (Finset.single_le_sum (fun s _ => prodSiteShare_nonneg_root k a s)
    (Finset.mem_univ s₀)).trans (sum_prodSiteShare_le_one k a)

/-! ### Unconditional `RateAudit.Law` on `Reentry.CProd k q` -/

theorem nuWtProd_nonneg (k : Fin 3) (q k' : ℕ) (c : Reentry.CProd k q) :
    0 ≤ Reentry.nuWtProd k q k' c := by
  cases c with
  | some p =>
      unfold Reentry.nuWtProd
      dsimp only
      split_ifs
      · exact div_nonneg (prodSiteShare_nonneg_root k _ p.1) (Nat.cast_nonneg _)
      · exact le_rfl
  | none =>
      unfold Reentry.nuWtProd
      dsimp only
      split_ifs with h0
      · norm_num
      · have hpos : (0 : ℚ) < ((Reentry.rootFiber k q k').card : ℚ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsum :
            ∑ p ∈ Reentry.rootFiber k q k',
              Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 ≤
            ((Reentry.rootFiber k q k').card : ℚ) := by
          refine (Finset.sum_le_sum fun p _ =>
            prodSiteShare_le_one k (Reentry.drawAll k (Fin q) p.2).1 p.1).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hdiv :
            (∑ p ∈ Reentry.rootFiber k q k',
              Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1) /
            ((Reentry.rootFiber k q k').card : ℚ) ≤ 1 :=
          (div_le_one hpos).mpr hsum
        linarith

theorem nuWtProd_unit (k : Fin 3) (q k' : ℕ) :
    ∑ c : Reentry.CProd k q, Reentry.nuWtProd k q k' c = 1 := by
  rw [Fintype.sum_option]
  let F := Reentry.rootFiber k q k'
  by_cases h0 : F.card = 0
  · have hnone : Reentry.nuWtProd k q k' none = 1 := if_pos h0
    have hsome : ∀ p : Fin (Event.width k) × Batch.Bucket q,
        Reentry.nuWtProd k q k' (some p) = 0 :=
      fun p => if_neg (fun hp => hp.2 h0)
    rw [hnone]
    simp_rw [hsome]
    simp
  · have hnone : Reentry.nuWtProd k q k' none =
        1 - (∑ p ∈ F, Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1) /
          (F.card : ℚ) := if_neg h0
    have hsome : ∀ p : Fin (Event.width k) × Batch.Bucket q,
        Reentry.nuWtProd k q k' (some p) =
          if p ∈ F then
            Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 / (F.card : ℚ)
          else 0 := by
      intro p
      unfold Reentry.nuWtProd
      dsimp only
      by_cases hp : p ∈ F
      · rw [if_pos ⟨hp, h0⟩, if_pos hp]
      · rw [if_neg (fun h => hp h.1), if_neg hp]
    rw [hnone]
    simp_rw [hsome]
    rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.sum_div]
    ring

/-- Conditional root-share law `RateAudit.Law (Reentry.CProd k q)` with weights `nuWtProd`. -/
def nuLawProd (k : Fin 3) (q k' : ℕ) :
    Short2755.Primary.RateAudit.Law (Reentry.CProd k q) where
  wt := Reentry.nuWtProd k q k'
  pos := nuWtProd_nonneg k q k'
  unit := nuWtProd_unit k q k'

/-! ### Zero-Share and Zero-Occupancy Vanishing at `t = 0` -/

theorem prodSiteShare_eq_zero_of_rootHits_zero (k : Fin 3) {q : ℕ}
    (s₀ : Fin (Event.width k)) (a : Batch.Bucket q)
    (h0 : Reentry.rootHits k s₀ a = 0) :
    Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀ = 0 := by
  have hno : ∀ h : Fin q, ((Reentry.drawAll k (Fin q) a).1 h).1 ≠ s₀ := by
    intro h heq
    have hmem : h ∈ Finset.univ.filter
        (fun h' : Fin q => ((Reentry.drawAll k (Fin q) a).1 h').1 = s₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩
    have hpos : 0 < Reentry.rootHits k s₀ a :=
      Finset.card_pos.mpr ⟨h, hmem⟩
    omega
  unfold Reentry.prodSiteShare
  have hsum : (∑ b₄ : Reentry.Bits 4,
      Reentry.omega4 k (Reentry.drawAll k (Fin q) a).1 s₀ b₄) = 0 := by
    refine Finset.sum_eq_zero fun b₄ _ => ?_
    unfold Reentry.omega4
    have hd : Reentry.depth4Count k (Reentry.drawAll k (Fin q) a).1 s₀ b₄ = 0 := by
      rw [depth4Count_eq_sum]
      refine Finset.sum_eq_zero fun h _ => if_neg ?_
      intro hp
      exact hno h (congrArg Prod.fst hp)
    simp [hd]
  rw [hsum, mul_zero]

private theorem one_le_sixteen_mul_sigma0_of_pos {c : ℕ} (hc : 1 ≤ c) :
    (1 : ℚ) ≤ 16 * ((c : ℚ) * Reentry.sigma0 c) := by
  rcases c with _ | _ | c
  · omega
  · unfold Reentry.sigma0
    norm_num
  · have hne : ((c + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show c + 2 ≠ 0 by omega)
    have hs : Reentry.sigma0 (c + 2) = 2 / ((c + 2 : ℕ) : ℚ) := by
      unfold Reentry.sigma0
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hs, mul_div_cancel₀ _ hne]
    norm_num

theorem rootHits_eq_zero_of_prodSiteShare_zero (k : Fin 3) {q : ℕ} (hq : 0 < q)
    (s₀ : Fin (Event.width k)) (a : Batch.Bucket q)
    (hsh : Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀ = 0) :
    Reentry.rootHits k s₀ a = 0 := by
  let a₀ := (Reentry.drawAll k (Fin q) a).1
  have hDpos : (0 : ℚ) < (q : ℚ) + 30 * (Reentry.tau4 k a₀ : ℚ) :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hq)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hcoef : (16 : ℚ) / ((q : ℚ) + 30 * (Reentry.tau4 k a₀ : ℚ)) ≠ 0 :=
    div_ne_zero (by norm_num) hDpos.ne'
  unfold Reentry.prodSiteShare at hsh
  have hsum0 : (∑ b₄ : Reentry.Bits 4, Reentry.omega4 k a₀ s₀ b₄) = 0 := by
    rcases mul_eq_zero.mp hsh with hc | hs
    · exact (hcoef hc).elim
    · exact hs
  have hno : ∀ h : Fin q, (a₀ h).1 ≠ s₀ := by
    intro h heq
    let b₄ := (corePrefix4 k (a₀ h)).2
    have hpref : corePrefix4 k (a₀ h) = (s₀, b₄) := Prod.ext heq rfl
    have hc1 : 1 ≤ Reentry.depth4Count k a₀ s₀ b₄ := by
      rw [depth4Count_eq_sum]
      have hterm : (1 : ℕ) ≤ if corePrefix4 k (a₀ h) = (s₀, b₄) then 1 else 0 := by
        rw [if_pos hpref]
      exact hterm.trans
        (Finset.single_le_sum
          (f := fun h' : Fin q => if corePrefix4 k (a₀ h') = (s₀, b₄) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ h))
    have homega0 : Reentry.omega4 k a₀ s₀ b₄ ≤ 0 := by
      have hle := Finset.single_le_sum (fun b _ => omega4_nonneg_root k a₀ s₀ b)
        (Finset.mem_univ b₄)
      linarith
    have hge1 : (1 : ℚ) ≤ 16 * Reentry.omega4 k a₀ s₀ b₄ :=
      one_le_sixteen_mul_sigma0_of_pos hc1
    linarith
  unfold Reentry.rootHits
  rw [Finset.card_eq_zero]
  ext h
  suffices hnot : h ∉ Finset.univ.filter (fun h' : Fin q => (a₀ h').1 = s₀) by
    simpa using hnot
  intro hm
  exact hno h (Finset.mem_filter.mp hm).2

private theorem step_site_eq_of_lt64 {x y : Site} (hx : x.val < 64) (hy : y.val < 64)
    {b1 b2 : Bool} (h : step x b1 = step y b2) : x.val = y.val := by
  have hv : (step x b1).val = (step y b2).val := congrArg Fin.val h
  have hb1 : b1.toNat ≤ 1 := by cases b1 <;> norm_num
  have hb2 : b2.toNat ≤ 1 := by cases b2 <;> norm_num
  change (2 * x.val + b1.toNat) % 2049 = (2 * y.val + b2.toNat) % 2049 at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

theorem atCore_eq_zero_of_rootHits_zero (k : Fin 3) {q : ℕ}
    (s₀ : Fin (Event.width k)) (a : Batch.Bucket q)
    (h0 : Reentry.rootHits k s₀ a = 0)
    (z : Reentry.Core k) (hz : z.1 = s₀) :
    Reentry.atCore k a z = 0 := by
  have hno : ∀ h : Fin q, ((Reentry.drawAll k (Fin q) a).1 h).1 ≠ s₀ := by
    intro h heq
    have hmem : h ∈ Finset.univ.filter
        (fun h' : Fin q => ((Reentry.drawAll k (Fin q) a).1 h').1 = s₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩
    have hpos : 0 < Reentry.rootHits k s₀ a := Finset.card_pos.mpr ⟨h, hmem⟩
    omega
  have hempty : Paths.targets (Reentry.helpers k a) (Reentry.keys k a)
      (Reentry.coreWord k z) 0 = ∅ := by
    ext w
    suffices hnot : w ∉ Paths.targets (Reentry.helpers k a) (Reentry.keys k a)
        (Reentry.coreWord k z) 0 by
      simpa using hnot
    intro hw
    have hd0 : Contacts.Direct (Reentry.helpers k a)
        (Contacts.fromRoute (Reentry.coreWord k z))
        (Reentry.keys k a) (Paths.digitAt 0 w) 0 := by
      unfold Paths.targets at hw
      have hall := (Finset.mem_filter.mp hw).2 (0 : Fin 4)
      simpa using hall
    unfold Contacts.Direct Contacts.Visited Contacts.GoodSend Contacts.Sibling at hd0
    have hwz : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = s₀.val := by
      have hc : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val :=
        (Reentry.canonical k).1 z
      rw [hc, hz]
    have hz64 : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val < 64 := by
      rw [hwz]
      exact lt_of_lt_of_le s₀.isLt (Event.limits k).2
    rcases hd0 with ⟨h, hvis⟩ | ⟨h, hsend, _⟩
    · have hf : (Reentry.helpers k a).pos h 1 =
          step ((Reentry.helpers k a).pos h 0) ((Reentry.helpers k a).dir h 0) :=
        (Reentry.helpers k a).follows h 0
      rw [hf] at hvis
      have hh0 : ((Reentry.helpers k a).pos h 0).val =
          (((Reentry.drawAll k (Fin q) a).1 h).1).val :=
        (Reentry.canonical k).1 ((Reentry.drawAll k (Fin q) a).1 h)
      have hh64 : ((Reentry.helpers k a).pos h 0).val < 64 := by
        rw [hh0]
        exact lt_of_lt_of_le (((Reentry.drawAll k (Fin q) a).1 h).1).isLt (Event.limits k).2
      have heq_val := step_site_eq_of_lt64 hh64 hz64 hvis
      rw [hh0, hwz] at heq_val
      exact hno h (Fin.ext heq_val)
    · have hh0 : ((Reentry.helpers k a).pos h 0).val =
          (((Reentry.drawAll k (Fin q) a).1 h).1).val :=
        (Reentry.canonical k).1 ((Reentry.drawAll k (Fin q) a).1 h)
      have hh64 : ((Reentry.helpers k a).pos h 0).val < 64 := by
        rw [hh0]
        exact lt_of_lt_of_le (((Reentry.drawAll k (Fin q) a).1 h).1).isLt (Event.limits k).2
      have heq_val := step_site_eq_of_lt64 hh64 hz64 hsend
      rw [hh0, hwz] at heq_val
      exact hno h (Fin.ext heq_val)
  have hmass : Lanes.mass (Paths.frames (Reentry.helpers k a) (Reentry.keys k a)
      (fun _ _ => false) (Reentry.coreWord k z)) = 0 := by
    rw [Paths.fraction]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by norm_num : 0 < 11)) ?_
    simp [hempty]
  unfold Reentry.atCore
  rw [hmass, zero_mul]

theorem siteRawScore_eq_zero_of_rootHits_zero (k : Fin 3) {q : ℕ}
    (s₀ : Fin (Event.width k)) (a : Batch.Bucket q)
    (h0 : Reentry.rootHits k s₀ a = 0) :
    Reentry.siteRawScore k s₀ a = 0 := by
  unfold Reentry.siteRawScore
  have hsum : (∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
      Reentry.atCore k a z) = 0 :=
    Finset.sum_eq_zero fun z hz =>
      atCore_eq_zero_of_rootHits_zero k s₀ a h0 z (Finset.mem_filter.mp hz).2
  rw [hsum, mul_zero]

theorem siteRawScore_eq_zero_of_prodSiteShare_zero (k : Fin 3) {q : ℕ} (hq : 0 < q)
    (s₀ : Fin (Event.width k)) (a : Batch.Bucket q)
    (hsh : Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀ = 0) :
    Reentry.siteRawScore k s₀ a = 0 :=
  siteRawScore_eq_zero_of_rootHits_zero k s₀ a
    (rootHits_eq_zero_of_prodSiteShare_zero k hq s₀ a hsh)

/-! ### Binomial Cardinality of `rootFiber` and Identity with `wRoot` -/

abbrev BucketRest (k : Fin 3) (q : ℕ) : Type :=
  (Fin q → Reentry.Bits 44) ×
    (Reentry.Strip (Fin q) × (Fin q → Event.Other k) × (Fin q → PhysicalRanks.Column))

def packedSplitEquiv (k : Fin 3) (q : ℕ) :
    Reentry.PackedAll k (Fin q) ≃ (Fin q → Fin (Event.width k)) × BucketRest k q where
  toFun y := (fun h => (y.1 h).1, (fun h => (y.1 h).2, y.2))
  invFun p := (fun h => (p.1 h, p.2.1 h), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def bucketSplitEquiv (k : Fin 3) (q : ℕ) :
    Batch.Bucket q ≃ (Fin q → Fin (Event.width k)) × BucketRest k q :=
  (Reentry.drawAll k (Fin q)).trans (packedSplitEquiv k q)

theorem card_bucket_eq (k : Fin 3) (q : ℕ) :
    Fintype.card (Batch.Bucket q) =
      (Event.width k) ^ q * Fintype.card (BucketRest k q) := by
  rw [Fintype.card_congr (bucketSplitEquiv k q), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private def hitSet {u q : ℕ} (s₀ : Fin u) (f : Fin q → Fin u) : Finset (Fin q) :=
  Finset.univ.filter fun h : Fin q => f h = s₀

private theorem card_hitSet_fiber {u q : ℕ} (s₀ : Fin u) (K : Finset (Fin q)) :
    (Finset.univ.filter (fun f : Fin q → Fin u => hitSet s₀ f = K)).card =
      (u - 1) ^ (q - K.card) := by
  let t (h : Fin q) : Finset (Fin u) := if h ∈ K then {s₀} else Finset.univ \ {s₀}
  have hpi : Finset.univ.filter (fun f : Fin q → Fin u => hitSet s₀ f = K) =
      Fintype.piFinset t := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.ext_iff, hitSet, t]
    refine forall_congr' fun h => ?_
    by_cases hh : h ∈ K
    · rw [if_pos hh, Finset.mem_singleton]
      exact ⟨fun e => e.mpr hh, fun e => ⟨fun _ => hh, fun _ => e⟩⟩
    · rw [if_neg hh, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun e => ⟨Finset.mem_univ _, fun hs => hh (e.mp hs)⟩,
        fun e => ⟨fun hs => (e.2 hs).elim, fun hk => (hh hk).elim⟩⟩
  rw [hpi, Fintype.card_piFinset]
  have hcard : ∀ h : Fin q, (t h).card = if h ∈ Finset.univ \ K then u - 1 else 1 := by
    intro h
    by_cases hh : h ∈ K
    · have hnot : h ∉ Finset.univ \ K := by simp [hh]
      rw [if_neg hnot]
      dsimp only [t]
      rw [if_pos hh, Finset.card_singleton]
    · have hmem : h ∈ Finset.univ \ K := by simp [hh]
      rw [if_pos hmem]
      dsimp only [t]
      rw [if_neg hh, Finset.card_sdiff_of_subset (Finset.subset_univ ({s₀} : Finset (Fin u))),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  simp_rw [hcard]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ K),
    Finset.card_univ, Fintype.card_fin]

private theorem sum_hitSet_card_eq {u q k' : ℕ} (hk' : k' ≤ q) (s₀ : Fin u) :
    (∑ f : Fin q → Fin u, if (hitSet s₀ f).card = k' then (1 : ℕ) else 0) =
      q.choose k' * (u - 1) ^ (q - k') := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := hitSet s₀)]
  have hinner : ∀ K : Finset (Fin q),
      (∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin u => hitSet s₀ f = K),
        if (hitSet s₀ f).card = k' then (1 : ℕ) else 0) =
      if K.card = k' then (u - 1) ^ (q - k') else 0 := by
    intro K
    have hcongr :
        (∑ f ∈ Finset.univ.filter (fun f : Fin q → Fin u => hitSet s₀ f = K),
          if (hitSet s₀ f).card = k' then (1 : ℕ) else 0) =
        ∑ _ ∈ Finset.univ.filter (fun f : Fin q → Fin u => hitSet s₀ f = K),
          (if K.card = k' then (1 : ℕ) else 0) :=
      Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, card_hitSet_fiber]
    by_cases hk : K.card = k'
    · rw [if_pos hk, if_pos hk, hk, mul_one]
    · rw [if_neg hk, if_neg hk, mul_zero]
  simp_rw [hinner]
  let g (m : ℕ) : ℕ := if m = k' then (u - 1) ^ (q - k') else 0
  change (∑ K ∈ (Finset.univ : Finset (Finset (Fin q))), g K.card) = _
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  have hsmul : ∀ m : ℕ, q.choose m • g m =
      if m = k' then q.choose m * (u - 1) ^ (q - k') else 0 := by
    intro m
    dsimp only [g]
    rw [nsmul_eq_mul, Nat.cast_id]
    by_cases hm : m = k'
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm, if_neg hm, mul_zero]
  have hcongr2 : (∑ m ∈ Finset.range (q + 1), q.choose m • g m) =
      ∑ m ∈ Finset.range (q + 1),
        if m = k' then q.choose m * (u - 1) ^ (q - k') else 0 :=
    Finset.sum_congr rfl fun m _ => hsmul m
  rw [hcongr2]
  exact sum_eq_single_of_mem (Finset.range (q + 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))
    (fun m => q.choose m * (u - 1) ^ (q - k'))

/-- Exact cardinality of `Reentry.rootFiber k q k'` for `k' ≤ q`. -/
theorem rootFiber_card_eq (k : Fin 3) {q k' : ℕ} (hk' : k' ≤ q) :
    (Reentry.rootFiber k q k').card =
      Event.width k * (q.choose k' * (Event.width k - 1) ^ (q - k')) *
        Fintype.card (BucketRest k q) := by
  unfold Reentry.rootFiber
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  have hper_site : ∀ s₀ : Fin (Event.width k),
      (∑ a : Batch.Bucket q, if Reentry.rootHits k s₀ a = k' then (1 : ℕ) else 0) =
        (q.choose k' * (Event.width k - 1) ^ (q - k')) * Fintype.card (BucketRest k q) := by
    intro s₀
    rw [← (bucketSplitEquiv k q).symm.sum_comp, Fintype.sum_prod_type]
    have hhits : ∀ (f : Fin q → Fin (Event.width k)) (rest : BucketRest k q),
        Reentry.rootHits k s₀ ((bucketSplitEquiv k q).symm (f, rest)) = (hitSet s₀ f).card := by
      intro f rest
      have h1 : (bucketSplitEquiv k q ((bucketSplitEquiv k q).symm (f, rest))).1 = f := by
        rw [Equiv.apply_symm_apply]
      unfold Reentry.rootHits hitSet
      have hfun : (fun h : Fin q =>
          ((Reentry.drawAll k (Fin q) ((bucketSplitEquiv k q).symm (f, rest))).1 h).1) = f := h1
      congr 1
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, congrFun hfun h]
    simp_rw [hhits]
    have hrest : ∀ f : Fin q → Fin (Event.width k),
        (∑ _ : BucketRest k q, if (hitSet s₀ f).card = k' then (1 : ℕ) else 0) =
          (if (hitSet s₀ f).card = k' then (1 : ℕ) else 0) * Fintype.card (BucketRest k q) := by
      intro f
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_comm]
    simp_rw [hrest]
    rw [← Finset.sum_mul, sum_hitSet_card_eq hk' s₀]
  simp_rw [hper_site]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

theorem card_bucketRest_pos (k : Fin 3) (q : ℕ) :
    0 < Fintype.card (BucketRest k q) :=
  Fintype.card_pos_iff.mpr
    ⟨(bucketSplitEquiv k q (fun _ => CellCommon.ticket0Cell)).2⟩

theorem card_bucket_pos (q : ℕ) :
    0 < Fintype.card (Batch.Bucket q) :=
  Fintype.card_pos_iff.mpr ⟨fun _ => CellCommon.ticket0Cell⟩

/-- Strict positivity `0 < (Reentry.rootFiber k q (j.val + 1)).card` for all `j : Fin q`. -/
theorem rootFiber_card_pos (k : Fin 3) {q : ℕ} (j : Fin q) :
    0 < (Reentry.rootFiber k q (j.val + 1)).card := by
  rw [rootFiber_card_eq k (Nat.succ_le_of_lt j.isLt)]
  have hw16 : 16 ≤ Event.width k := by
    unfold Event.width
    exact Nat.le_mul_of_pos_right 16 (Nat.two_pow_pos k.val)
  have hw : 0 < Event.width k := by omega
  have hw1 : 0 < Event.width k - 1 := by omega
  have hch : 0 < q.choose (j.val + 1) := Nat.choose_pos (Nat.succ_le_of_lt j.isLt)
  exact Nat.mul_pos (Nat.mul_pos hw (Nat.mul_pos hch (Nat.pow_pos hw1)))
    (card_bucketRest_pos k q)

theorem rootFiber_nonempty (k : Fin 3) {q : ℕ} (j : Fin q) :
    (Reentry.rootFiber k q (j.val + 1)).Nonempty :=
  Finset.card_pos.mp (rootFiber_card_pos k j)

/-- Exact identity `|rootFiber| / |Bucket q| = CellCommon.wRoot (Event.width k) q j`. -/
theorem rootFiber_card_div_bucket (k : Fin 3) {q : ℕ} (j : Fin q) :
    ((Reentry.rootFiber k q (j.val + 1)).card : ℚ) /
      (Fintype.card (Batch.Bucket q) : ℚ) =
    CellCommon.wRoot (Event.width k) q j := by
  rw [rootFiber_card_eq k (Nat.succ_le_of_lt j.isLt), card_bucket_eq k q]
  have hrest : (Fintype.card (BucketRest k q) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_bucketRest_pos k q)).ne'
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [mul_div_mul_right _ _ hrest]
  unfold CellCommon.wRoot
  ring

/-! ### Exact Fiber `fee1` / `Law.ev` Identities and Proof of `hfeeAt` -/

theorem card_mul_fee1_nuLawProd (k : Fin 3) {q : ℕ} (j : Fin q) {θ : ℚ} (hθ : 0 ≤ θ) :
    ((Reentry.rootFiber k q (j.val + 1)).card : ℚ) *
      Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q) θ =
    ∑ p ∈ Reentry.rootFiber k q (j.val + 1),
      Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 *
        Moment.fee θ (Reentry.ZProd k q (some p)) := by
  let F := Reentry.rootFiber k q (j.val + 1)
  have hFpos : 0 < F.card := rootFiber_card_pos k j
  have hF0 : F.card ≠ 0 := hFpos.ne'
  have hFq : (F.card : ℚ) ≠ 0 := (Nat.cast_pos.mpr hFpos).ne'
  unfold Reentry.fee1 Short2755.Primary.RateAudit.Law.ev nuLawProd
  dsimp only
  rw [Fintype.sum_option]
  have hnone : Reentry.ZProd k q none = 0 := rfl
  rw [hnone, Draw2754P.FeeShare.fee_at_zero hθ, mul_zero, zero_add]
  have hsome : ∀ p : Fin (Event.width k) × Batch.Bucket q,
      Reentry.nuWtProd k q (j.val + 1) (some p) *
        Moment.fee θ (Reentry.ZProd k q (some p)) =
      if p ∈ F then
        (Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 *
          Moment.fee θ (Reentry.ZProd k q (some p))) / (F.card : ℚ)
      else 0 := by
    intro p
    unfold Reentry.nuWtProd
    dsimp only
    by_cases hp : p ∈ F
    · rw [if_pos ⟨hp, hF0⟩, if_pos hp, div_mul_eq_mul_div]
    · rw [if_neg (fun h => hp h.1), if_neg hp, zero_mul]
  simp_rw [hsome]
  rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.sum_div, mul_div_cancel₀ _ hFq]

theorem prodSiteShare_mul_fee_ZProd_eq (k : Fin 3) {q : ℕ} (hq : 0 < q)
    {θ : ℚ} (hθ : 0 ≤ θ) (p : Fin (Event.width k) × Batch.Bucket q) :
    Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 *
      Moment.fee θ (Reentry.ZProd k q (some p)) =
    Moment.fee (Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 * θ)
      (Reentry.siteRawScore k p.1 p.2) := by
  let sh := Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1
  by_cases h0 : sh = 0
  · have hX0 : Reentry.siteRawScore k p.1 p.2 = 0 :=
      siteRawScore_eq_zero_of_prodSiteShare_zero k hq p.1 p.2 h0
    change sh * Moment.fee θ (Reentry.ZProd k q (some p)) =
      Moment.fee (sh * θ) (Reentry.siteRawScore k p.1 p.2)
    rw [h0, hX0, zero_mul, zero_mul, Draw2754P.FeeShare.fee_at_zero le_rfl]
  · have hpos : 0 < sh :=
      lt_of_le_of_ne (prodSiteShare_nonneg_root k _ p.1) (Ne.symm h0)
    have hZ : Reentry.ZProd k q (some p) = Reentry.siteRawScore k p.1 p.2 / sh := by
      unfold Reentry.ZProd
      dsimp only
      exact if_neg h0
    have hsc := Draw2754P.FeeShare.fee_scale
      (c := sh) (b := θ) (x := Reentry.siteRawScore k p.1 p.2 / sh) hpos
    rw [mul_div_cancel₀ _ h0] at hsc
    change sh * Moment.fee θ (Reentry.ZProd k q (some p)) =
      Moment.fee (sh * θ) (Reentry.siteRawScore k p.1 p.2)
    rw [hZ, ← hsc]

/-- Equation (1) of the root-share reduction: `fee1` under `nuLawProd` equals the uniform
    fiber expectation of `Moment.fee (prodSiteShare * θ) siteRawScore`. -/
theorem fee1_nuLawProd_eq (k : Fin 3) {q : ℕ} (j : Fin q) {θ : ℚ} (hθ : 0 ≤ θ) :
    Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q) θ =
      (∑ p ∈ Reentry.rootFiber k q (j.val + 1),
        Moment.fee (Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 * θ)
          (Reentry.siteRawScore k p.1 p.2)) /
      ((Reentry.rootFiber k q (j.val + 1)).card : ℚ) := by
  have hq : 0 < q := Nat.zero_lt_of_lt j.isLt
  have hFq : ((Reentry.rootFiber k q (j.val + 1)).card : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (rootFiber_card_pos k j)).ne'
  have hcard := card_mul_fee1_nuLawProd k j hθ
  have hsum : ∑ p ∈ Reentry.rootFiber k q (j.val + 1),
      Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 *
        Moment.fee θ (Reentry.ZProd k q (some p)) =
      ∑ p ∈ Reentry.rootFiber k q (j.val + 1),
        Moment.fee (Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 * θ)
          (Reentry.siteRawScore k p.1 p.2) :=
    Finset.sum_congr rfl fun p _ => prodSiteShare_mul_fee_ZProd_eq k hq hθ p
  rw [← hsum, ← hcard, mul_div_cancel_left₀ _ hFq]

/-- At `θ = 0`, `(nuLawProd k q (j.val + 1)).ev (ZProd k q)` is the exact uniform fiber mean
    of `siteRawScore k p.1 p.2` over `p ∈ rootFiber k q (j.val + 1)` (`prodSiteShare` cancels). -/
theorem ev_nuLawProd_ZProd_eq (k : Fin 3) {q : ℕ} (j : Fin q) :
    (nuLawProd k q (j.val + 1)).ev (Reentry.ZProd k q) =
      (∑ p ∈ Reentry.rootFiber k q (j.val + 1), Reentry.siteRawScore k p.1 p.2) /
        ((Reentry.rootFiber k q (j.val + 1)).card : ℚ) := by
  have hev : (nuLawProd k q (j.val + 1)).ev (Reentry.ZProd k q) =
      Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q) 0 := by
    unfold Reentry.fee1 Short2755.Primary.RateAudit.Law.ev
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [Draw2754P.DiagLemmas.fee_zero (ZProd_nonneg_root k q c)]
  rw [hev, fee1_nuLawProd_eq k j le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_zero, Draw2754P.DiagLemmas.fee_zero (siteRawScore_nonneg_root k p.1 p.2)]

theorem unitCap_mul_ordinaryMass_eq_sum (k : Fin 3) {q : ℕ} (a : Batch.Bucket q) :
    Load.unitCap k * Reentry.ordinaryMass k a =
      ∑ s₀ : Fin (Event.width k), Reentry.siteRawScore k s₀ a := by
  unfold Reentry.ordinaryMass
  rw [Reentry.targetMean k a]
  unfold Reentry.avg Reentry.siteRawScore
  rw [← Finset.mul_sum,
    Finset.sum_fiberwise (s := Finset.univ) (g := fun z : Reentry.Core k => z.1)
      (f := Reentry.atCore k a)]
  ring

/-- Cell-level `hfeeAt` inequality for the two-stage Product root law `(nuLawProd, ZProd)`. -/
theorem hfeeAt_prod (k : Fin 3) (i : Fin 28) (θ : ℚ) (hθ : 0 ≤ θ) :
    Reentry.rd k i (Reentry.ordFeeAt θ) ≤
      ∑ j : Fin (i.val + 1),
        CellCommon.wRoot (Event.width k) (i.val + 1) j *
          Reentry.fee1 (nuLawProd k (i.val + 1) (j.val + 1))
            (Reentry.ZProd k (i.val + 1)) θ := by
  let q := i.val + 1
  have hq : 0 < q := Nat.succ_pos i.val
  rw [Reentry.rd_ordFeeAt k i θ]
  unfold Reentry.avg
  have hBnn : (0 : ℚ) ≤ (Fintype.card (Batch.Bucket q) : ℚ) := Nat.cast_nonneg _
  have hper_bucket : ∀ a : Batch.Bucket q,
      Moment.fee θ (Load.unitCap k * Reentry.ordinaryMass k a) ≤
        ∑ s₀ : Fin (Event.width k),
          Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀ *
            Moment.fee θ (Reentry.ZProd k q (some (s₀, a))) := by
    intro a
    rw [unitCap_mul_ordinaryMass_eq_sum k a]
    have hsplit := Draw2754P.FeeShare.fee_share_scaled hθ
      (fun s₀ : Fin (Event.width k) =>
        Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀)
      (fun s₀ : Fin (Event.width k) => Reentry.siteRawScore k s₀ a)
      (fun s₀ => prodSiteShare_nonneg_root k _ s₀)
      (fun s₀ => siteRawScore_nonneg_root k s₀ a)
      (sum_prodSiteShare_le_one k (Reentry.drawAll k (Fin q) a).1)
      (fun s₀ h0 => siteRawScore_eq_zero_of_prodSiteShare_zero k hq s₀ a h0)
    refine hsplit.trans (le_of_eq (Finset.sum_congr rfl fun s₀ _ => ?_))
    by_cases h0 : Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀ = 0
    · rw [h0, zero_mul, zero_mul]
    · have hZ : Reentry.ZProd k q (some (s₀, a)) =
          Reentry.siteRawScore k s₀ a /
            Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀ := by
        unfold Reentry.ZProd
        dsimp only
        exact if_neg h0
      rw [hZ]
  have hsum_le :
      (∑ a : Batch.Bucket q, Moment.fee θ (Load.unitCap k * Reentry.ordinaryMass k a)) ≤
      ∑ a : Batch.Bucket q, ∑ s₀ : Fin (Event.width k),
        Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀ *
          Moment.fee θ (Reentry.ZProd k q (some (s₀, a))) :=
    Finset.sum_le_sum fun a _ => hper_bucket a
  have hgroup :
      (∑ a : Batch.Bucket q, ∑ s₀ : Fin (Event.width k),
        Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) a).1 s₀ *
          Moment.fee θ (Reentry.ZProd k q (some (s₀, a)))) =
      ∑ j : Fin q,
        ((Reentry.rootFiber k q (j.val + 1)).card : ℚ) *
          Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q) θ := by
    rw [Finset.sum_comm,
      ← Fintype.sum_prod_type (fun p : Fin (Event.width k) × Batch.Bucket q =>
        Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 *
          Moment.fee θ (Reentry.ZProd k q (some p)))]
    let hitFin (p : Fin (Event.width k) × Batch.Bucket q) : Fin (q + 1) :=
      ⟨Reentry.rootHits k p.1 p.2,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin q))⟩
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := hitFin), Fin.sum_univ_succ]
    have hzero :
        (∑ p ∈ Finset.univ.filter (fun p => hitFin p = 0),
          Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 *
            Moment.fee θ (Reentry.ZProd k q (some p))) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hh0 : Reentry.rootHits k p.1 p.2 = 0 :=
        congrArg Fin.val (Finset.mem_filter.mp hp).2
      rw [prodSiteShare_eq_zero_of_rootHits_zero k p.1 p.2 hh0, zero_mul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfib : Finset.univ.filter (fun p => hitFin p = j.succ) =
        Reentry.rootFiber k q (j.val + 1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Reentry.rootFiber,
        Fin.ext_iff, Fin.val_succ, hitFin]
    rw [hfib, ← card_mul_fee1_nuLawProd k j hθ]
  refine (div_le_div_of_nonneg_right hsum_le hBnn).trans (le_of_eq ?_)
  rw [hgroup, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_right_comm, rootFiber_card_div_bucket k j]

end
end Uniform2754.ChainDetailed.Product
