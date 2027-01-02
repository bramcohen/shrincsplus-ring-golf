import Uniform2752FinalPProductStepsR4
/-!
Statement and proofs; built by the lead before landing.

Part 5 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
built) with the one-block rank step taken as the NAMED INPUT `[Fact (RankStepHolds sharedEBank)]`
(`Uniform2752FinalPProductRankStep`) in place of `RanksV2.rankGroup_step_le`, from
`retained_sector_step_le` (part 6) on. Namespace `Uniform2754.ChainDetailed.Product.StepsR`.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankStep
open scoped Classical BigOperators NNRat
noncomputable section

namespace StepsR

/-! ### Prefix Linear Value Factorization and First-Discard Scalar Leaf Bound -/

theorem value_zero_le_prefix_prod (k : Fin 3) {q j : ℕ} (hj11 : j ≤ 11)
    (z : Reentry.Core k) (K : Finset (Fin q)) (Rp : Fin j → Fin q → Reentry.Run)
    {a : Fin q → Reentry.Core k} (ha : a ∈ Fintype.piFinset (recSet k z K (extRun Rp) j)) :
    let v := Reentry.coreWord k z
    let U := Reentry.unitTerms (Reentry.routeOf k) v Reentry.unitScale Reentry.scalePos.le
    Reentry.value (Reentry.routeOf k) v U a 0 0 ≤
      (∏ b : Fin j, blockLinProb b.val (Rp b)) *
        Reentry.value (Reentry.routeOf k) v U a j 0 := by
  intro v
  let w := Contacts.fromRoute v
  intro U
  have hm_lt : ∀ (b : Fin j) (h : Fin q),
      Reentry.Models (Reentry.routeOf k (a h)) w (4 * b.val) (Rp b h) := by
    intro b h
    have hb11 : b.val < 11 := lt_of_lt_of_le b.isLt hj11
    have ha_b1 : a h ∈ recSet k z K (extRun Rp) (b.val + 1) h :=
      recSet_subset_le k z K (extRun Rp) b.isLt h (Fintype.mem_piFinset.mp ha h)
    unfold recSet at ha_b1
    rw [dif_pos hb11] at ha_b1
    have hm1 := (mem_filter_iff.mp ha_b1).2
    have hr_eq : extRun Rp ⟨b.val, hb11⟩ h = Rp b h := by
      unfold extRun; exact dif_pos b.isLt
    rwa [hr_eq] at hm1
  have hstep : ∀ b : Fin j,
      Reentry.value (Reentry.routeOf k) v U a b.val 0 ≤
        blockLinProb b.val (Rp b) *
          Reentry.value (Reentry.routeOf k) v U a (b.val + 1) 0 := by
    intro b
    have hb11 : b.val < 11 := lt_of_lt_of_le b.isLt hj11
    have hsplit := Reentry.stripSplit (⟨b.val, hb11⟩ : Fin 11)
      (Reentry.score (Reentry.routeOf k ∘ a) v (U a).m (U a).d (U a).x b.val 0)
    change Reentry.avg _ ≤ _
    rw [hsplit, Fintype.card_fin]
    unfold blockLinProb
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z_b _ => ?_
    have hdeb := Reentry.ChainBins.debitRow (p := Reentry.routeOf k ∘ a) (v := v)
      (b := ⟨b.val, hb11⟩) (r := Rp b) (hm_lt b) (U a).hm (U a).hd (U a).hx z_b 0
    unfold Reentry.ChainBins.row at hdeb
    rw [if_pos (Or.inl rfl)] at hdeb
    exact hdeb
  have hiter : ∀ n : ℕ, (hn : n ≤ j) →
      Reentry.value (Reentry.routeOf k) v U a 0 0 ≤
        (∏ b ∈ (Finset.univ : Finset (Fin j)).filter (fun b => b.val < n),
          blockLinProb b.val (Rp b)) *
        Reentry.value (Reentry.routeOf k) v U a n 0 := by
    intro n
    induction n with
    | zero =>
        intro _
        have hemp : (Finset.univ : Finset (Fin j)).filter (fun b => b.val < 0) = ∅ := by
          ext b; simp
        rw [hemp, Finset.prod_empty, one_mul]
    | succ n ih =>
        intro hnj
        have hn_lt : n < j := Nat.lt_of_succ_le hnj
        have h1 := ih hn_lt.le
        have h2 := hstep ⟨n, hn_lt⟩
        have hprod_nn : 0 ≤ ∏ b ∈ (Finset.univ : Finset (Fin j)).filter (fun b => b.val < n),
            blockLinProb b.val (Rp b) :=
          Finset.prod_nonneg fun b _ => blockLinProb_nonneg b.val (Rp b)
        have hins : (Finset.univ : Finset (Fin j)).filter (fun b => b.val < n + 1) =
            insert ⟨n, hn_lt⟩
              ((Finset.univ : Finset (Fin j)).filter (fun b => b.val < n)) := by
          ext b
          simp only [mem_filter_iff, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨n, hn_lt⟩ : Fin j) ∉
            (Finset.univ : Finset (Fin j)).filter (fun b => b.val < n) := by
          simp
        refine h1.trans ?_
        refine (mul_le_mul_of_nonneg_left h2 hprod_nn).trans (le_of_eq ?_)
        rw [hins, Finset.prod_insert hnot]
        try ring
  have hfull := hiter j le_rfl
  have hall : (Finset.univ : Finset (Fin j)).filter (fun b => b.val < j) = Finset.univ := by
    ext b; simp [b.isLt]
  rwa [hall] at hfull

/-- Outside-root accounting at depth `j ≤ 11`: `1 ≤ (39/40)^(q - K.card) * (∏_{b < j} ρ^(m_b)) * ρ^(n_j)`. -/
theorem one_le_prefix_rho_drop {q j : ℕ} (hj11 : j ≤ 11)
    (K : Finset (Fin q)) (Rp : Fin j → Fin q → Reentry.Run) :
    let R := extRun Rp
    let st_j := statusToMix j (recStatus K R j)
    let n_j := q - st_j.k - st_j.x - st_j.y - st_j.h
    (1 : ℚ) ≤
      ((39 : ℚ) / 40) ^ (q - K.card) *
        (∏ b : Fin j,
          rho ^ (Finset.univ.filter fun h : Fin q =>
            Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧
              Rp b h ≠ .dark).card) *
        rho ^ n_j := by
  intro R
  let s_kind (h : Fin q) := Reentry.Paired.ChainHistory.kind j (recStatus K R j h)
  intro st_j
  intro n_j
  have hbal := Uniform2754.Small.sizes s_kind
  rw [Fintype.card_fin] at hbal
  have hfree_le_n : (Reentry.ChainBins.Group.pool s_kind .free).card ≤ n_j := by
    have hk : st_j.k = Uniform2754.Small.size s_kind .center := rfl
    have hx : st_j.x = Uniform2754.Small.size s_kind .one := rfl
    have hy : st_j.y = Uniform2754.Small.size s_kind .two := rfl
    have hh : st_j.h = Uniform2754.Small.size s_kind .fresh := rfl
    have hf : (Reentry.ChainBins.Group.pool s_kind .free).card =
        Uniform2754.Small.size s_kind .free := rfl
    dsimp only [n_j]
    omega
  let Q_dark := Finset.univ.filter fun h : Fin q => h ∉ K ∧ ∀ b : Fin j, Rp b h = .dark
  let A_act := Finset.univ.filter fun h : Fin q => h ∉ K ∧ ¬ (∀ b : Fin j, Rp b h = .dark)
  have hKc_eq : q - K.card = Q_dark.card + A_act.card := by
    have hc : (Kᶜ).card = q - K.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hpart : Kᶜ = Q_dark ∪ A_act := by
      ext h
      simp only [Finset.mem_compl, Q_dark, A_act, Finset.mem_union, mem_filter_iff,
        Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint Q_dark A_act :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter_iff.mp h2).2.2 (mem_filter_iff.mp h1).2.2
    rw [← hc, hpart, Finset.card_union_of_disjoint hdisj]
  have hQ_sub : Q_dark ⊆ Reentry.ChainBins.Group.pool s_kind .free := by
    intro h hh
    obtain ⟨_, hnK, hdark⟩ := mem_filter_iff.mp hh
    have hpend : recStatus K R j h = .pending := by
      rw [recStatus_eq_pending_iff K R h j hj11]
      refine ⟨hnK, fun b hb => ?_⟩
      dsimp only [R]
      unfold extRun
      rw [dif_pos hb]
      exact hdark ⟨b.val, hb⟩
    exact mem_filter_iff.mpr ⟨Finset.mem_univ h, by dsimp only [s_kind]; rw [hpend]; rfl⟩
  have hA_le : A_act.card ≤
      ∑ b : Fin j, (Finset.univ.filter fun h : Fin q =>
        Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧
          Rp b h ≠ .dark).card := by
    have hsub : A_act ⊆ Finset.univ.biUnion (fun b : Fin j =>
        Finset.univ.filter fun h : Fin q =>
          Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧ Rp b h ≠ .dark) := by
      intro h hh
      obtain ⟨_, hnK, hnot_all⟩ := mem_filter_iff.mp hh
      let actB : Finset (Fin j) := Finset.univ.filter fun b : Fin j => Rp b h ≠ .dark
      have hne_B : actB.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hnot_all fun b => ?_
        by_contra hnd
        have hb_mem : b ∈ actB := mem_filter_iff.mpr ⟨Finset.mem_univ b, hnd⟩
        rw [hemp] at hb_mem
        exact Finset.notMem_empty b hb_mem
      let b₀ := actB.min' hne_B
      have hb₀_nd : Rp b₀ h ≠ .dark := (mem_filter_iff.mp (Finset.min'_mem actB hne_B)).2
      have hpend₀ : recStatus K R b₀.val h = .pending := by
        rw [recStatus_eq_pending_iff K R h b₀.val (b₀.isLt.le.trans hj11)]
        refine ⟨hnK, fun b' hb' => ?_⟩
        dsimp only [R]
        unfold extRun
        rw [dif_pos (lt_trans hb' b₀.isLt)]
        by_contra hnd
        exact (not_le_of_gt hb')
          (Finset.min'_le actB ⟨b'.val, lt_trans hb' b₀.isLt⟩
            (mem_filter_iff.mpr ⟨Finset.mem_univ _, hnd⟩))
      exact Finset.mem_biUnion.mpr ⟨b₀, Finset.mem_univ b₀,
        mem_filter_iff.mpr ⟨Finset.mem_univ h, ⟨(by rw [hpend₀]; intro hc; cases hc), hb₀_nd⟩⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hexp_le : q - K.card ≤
      (∑ b : Fin j, (Finset.univ.filter fun h : Fin q =>
        Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧
          Rp b h ≠ .dark).card) + n_j := by
    have hQ_le : Q_dark.card ≤ n_j := (Finset.card_le_card hQ_sub).trans hfree_le_n
    omega
  have hpow_sum :
      (∏ b : Fin j,
        rho ^ (Finset.univ.filter fun h : Fin q =>
          Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧
            Rp b h ≠ .dark).card) =
      rho ^ (∑ b : Fin j,
        (Finset.univ.filter fun h : Fin q =>
          Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧
            Rp b h ≠ .dark).card) := by
    have haux : ∀ S : Finset (Fin j),
        (∏ b ∈ S,
          rho ^ (Finset.univ.filter fun h : Fin q =>
            Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧
              Rp b h ≠ .dark).card) =
        rho ^ (∑ b ∈ S,
          (Finset.univ.filter fun h : Fin q =>
            Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) ≠ .center ∧
              Rp b h ≠ .dark).card) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert b S hb ih =>
          rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, pow_add]
    exact haux Finset.univ
  rw [hpow_sum, mul_assoc, ← pow_add]
  have hcancel : ((39 : ℚ) / 40) ^ (q - K.card) * rho ^ (q - K.card) = 1 := by
    rw [← mul_pow]; unfold rho; norm_num
  rw [← hcancel]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by unfold rho; norm_num) hexp_le)
    (by positivity)

/-- First-discard scalar leaf bound at block `j < 11`: bounds any sector `(A, W, L)` against
    `rad j s_j.k m / 2^244 * afterFee * ρ^(n_j)` via `receipt_of_cellScalar`, `Spill.dropPrice`,
    and `fullRadius_of_cellScalar`. -/
theorem drop_sector_leaf_le {k : Fin 3} {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {rad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow q (Event.width k) valT scalar0 rad = true)
    (z : Reentry.Core k) (K : Finset (Fin q))
    {j : ℕ} (hj : j < 11) (Rp : Fin j → Fin q → Reentry.Run)
    (hvp : ValidPrefix (Event.width k) K Rp)
    (hne_j : ∀ h : Fin q, (recSet k z K (extRun Rp) j h).Nonempty)
    (t_prof : Fin q → Fin 4)
    (ht_prof : ∀ h slot,
      Reentry.Paired.ChainHistory.rateAt (Event.width k) j slot (recStatus K (extRun Rp) j h) ≤
        Reentry.Paired.ChainHistory.envelope (Event.width k) j (t_prof h) slot
          (Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h)))
    {A W L : Finset (Fin q)}
    (hA : A ⊆ Reentry.ChainBins.Group.pool
      (fun h => Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h)) .free)
    (hW : W ⊆ Reentry.ChainBins.Group.pool
      (fun h => Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h)) .older)
    (hL : L ⊆ Reentry.ChainBins.Group.pool
      (fun h => Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h)) .fresh)
    (r : ℕ) :
    let u := Event.width k
    let R₀ := extRun Rp
    let S_j := recSet k z K R₀ j
    let g_j := recStatus K R₀ j
    let s_kind := fun h : Fin q => Reentry.Paired.ChainHistory.kind j (g_j h)
    let st_j := statusToMix j g_j
    let n_j := q - st_j.k - st_j.x - st_j.y - st_j.h
    let m := A.card + W.card + L.card
    (∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
      ∑ a ∈ Fintype.piFinset (fun h =>
        (S_j h).filter fun x =>
          Reentry.Models (Reentry.routeOf k x)
            (Contacts.fromRoute (Reentry.coreWord k z)) (4 * j)
            (Reentry.ChainBins.Group.route idx h).run),
      (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)) ≤
    prefixFactor k K Rp *
      prefixApply u K Rp
        (fun _ =>
          Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
            Reentry.ChainBins.Spill.uplift A.card W.card L.card *
            ((rad j st_j.k m : ℚ) / (2 : ℚ) ^ 244) *
            Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card *
            rho ^ n_j) r := by
  intro u
  let v := Reentry.coreWord k z
  let w := Contacts.fromRoute v
  intro R₀
  intro S_j
  intro g_j
  let M_j (h : Fin q) : ℚ := Reentry.rootMass u K h * recSlotPrice k K R₀ h j
  intro s_kind
  intro st_j
  intro n_j
  intro m
  let U := Reentry.unitTerms (Reentry.routeOf k) v Reentry.unitScale Reentry.scalePos.le (H := Fin q)
  have hu : Reentry.Width u := Reentry.widthOK k
  have auth := Reentry.canonical k
  have hw : (w.site 0).val < u := by
    have h1 : (w.site 0).val = z.1.val := auth.1 z
    rw [h1]; exact z.1.isLt
  have hp : ∀ x : Reentry.Core k, ((Reentry.routeOf k x).site 0).val < u :=
    fun x => by rw [auth.1 x]; exact x.1.isLt
  have hrec := receipt_of_cellScalar hlow hu hq28 hcell
  let F_scal (b : ℕ) : Reentry.ChainBins.Table (Fin q) :=
    Uniform2754.Small.scalarTable (111 / 100) (fun i => (valT b i : ℚ) / (2 ^ 244 : ℚ))
  have qGood_next : Reentry.ChainBins.Good (H := Fin q) (Reentry.routeOf k) Prod.fst v U
      (j + 1) (F_scal (j + 1)) :=
    Reentry.ChainBins.allBlocks hu hw hp hrec.nz
      (fun b hb => Reentry.ChainBins.validStep hu (Reentry.routeOf k) Prod.fst v
        (hrec.nz _ hb) (hrec.step b hb))
      (Reentry.ChainBins.lastGood (Reentry.routeOf k) Prod.fst v hu hw Reentry.scalePos
        (Reentry.ChainBins.tight (Reentry.routeOf k) Prod.fst v hu hw hrec.last))
      (j + 1) hj
  have hold_j : ∀ h : Fin q, Reentry.Paired.History (Reentry.routeOf k) Prod.fst w
      (S_j h) j (M_j h) (g_j h) :=
    fun h => recSet_history k z K R₀ h j hj.le (hne_j h)
  have hog_j : ∀ h : Fin q, Reentry.Paired.ChainHistory.ordinary (g_j h) :=
    fun h => recStatus_ordinary K R₀ j h
  have hMj_nn : ∀ h : Fin q, 0 ≤ M_j h := fun h =>
    mul_nonneg (by unfold Reentry.rootMass; split_ifs <;> positivity)
      (recSlotPrice_nonneg k K R₀ h j)
  -- Helper: `(route idx h) = .plain (route idx h).run` for all `idx : Keys`
  have hroute_plain : ∀ (idx : Reentry.ChainBins.Group.Keys u j s_kind) (h : Fin q),
      Reentry.ChainBins.Group.route idx h =
        Reentry.Paired.Choice.plain (Reentry.ChainBins.Group.route idx h).run := by
    intro idx h
    have key : ∀ X ∈ Reentry.ChainBins.choices u j (s_kind h),
        X = Reentry.Paired.Choice.plain X.run := by
      intro X hX
      unfold Reentry.ChainBins.choices at hX
      obtain ⟨rn, _, rfl⟩ := List.mem_map.mp hX
      rfl
    exact key _ (List.get_mem _ _)
  -- Bound each `idx ∈ sector` by `(∏ b < j, blockLinProb) * (∏ M_j) * (∏ tariff) * Group.weight`
  have hper_idx : ∀ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
      (∑ a ∈ Fintype.piFinset (fun h =>
        (S_j h).filter fun x =>
          Reentry.Models (Reentry.routeOf k x) w (4 * j)
            (Reentry.ChainBins.Group.route idx h).run),
        (suffixScoreAtV2 k a v 0 r : ℚ)) ≤
      (∏ b : Fin j, blockLinProb b.val (Rp b)) *
        (∏ h : Fin q, M_j h) *
        ((∏ h : Fin q, Reentry.ChainBins.tariff u j (t_prof h) (s_kind h)
          (Reentry.ChainBins.Group.route idx h)) *
         Reentry.ChainBins.Group.weight j 0 s_kind (F_scal (j + 1))
          (Reentry.ChainBins.Group.route idx)) := by
    intro idx _
    let T_idx (h : Fin q) :=
      (S_j h).filter fun x =>
        Reentry.Models (Reentry.routeOf k x) w (4 * j)
          (Reentry.ChainBins.Group.route idx h).run
    have hval_eq : ∀ a : Fin q → Reentry.Core k,
        (suffixScoreAtV2 k a v 0 0 : ℚ) = Reentry.value (Reentry.routeOf k) v U a 0 0 := by
      intro a
      rw [suffixScoreAtV2_zero_lane_eq]
      have hm_eq : (Reentry.guardData (Reentry.routeOf k ∘ a)).m v =
          (Reentry.guardLaw (Fin q)).ev ((Reentry.guardData (Reentry.routeOf k ∘ a)).g v) := by
        rw [Reentry.guardMean]
        exact congrArg Reentry.avg (funext fun c =>
          pow_one (PhysicalRanks.fraction (w.site 44)
            (Reentry.couple ((fun h => (Reentry.routeOf k (a h)).site 44), c))))
      unfold Reentry.value Reentry.balance U Reentry.unitTerms Reentry.terms suffixMass
      refine congrArg Reentry.avg (funext fun ys => ?_)
      dsimp only [Reentry.score]
      rw [ite_self]
      unfold Lanes.pay
      rw [if_pos rfl, hm_eq]
      ring
    -- Reduce `suffixScoreAtV2 k a v 0 r` to `(∏ b < j, blockLinProb) * value a j 0`
    have ha_le : ∀ a ∈ Fintype.piFinset T_idx,
        (suffixScoreAtV2 k a v 0 r : ℚ) ≤
          (∏ b : Fin j, blockLinProb b.val (Rp b)) *
            Reentry.value (Reentry.routeOf k) v U a j 0 := by
      intro a ha
      have ha_Sj : a ∈ Fintype.piFinset S_j := by
        rw [Fintype.mem_piFinset] at ha ⊢
        exact fun h => (mem_filter_iff.mp (ha h)).1
      exact (suffixScoreAtV2_le_zero_lane k a v r).trans
        ((hval_eq a).le.trans (value_zero_le_prefix_prod k hj.le z K Rp ha_Sj))
    have hP_nn : 0 ≤ ∏ b : Fin j, blockLinProb b.val (Rp b) :=
      Finset.prod_nonneg fun b _ => blockLinProb_nonneg b.val (Rp b)
    have hwt_nn : 0 ≤ Reentry.ChainBins.Group.weight j 0 s_kind (F_scal (j + 1))
        (Reentry.ChainBins.Group.route idx) :=
      div_nonneg (Finset.sum_nonneg fun _ _ =>
        Reentry.ChainBins.rowPos _ _ _ _ (hrec.nz (j + 1) hj _)) (by positivity)
    by_cases hne_T : ∀ h : Fin q, (T_idx h).Nonempty
    · have hmatch_T : ∀ h : Fin q, ∀ x ∈ T_idx h,
          Reentry.Paired.Choice.Matches (Reentry.routeOf k x) w (4 * j)
            (Reentry.ChainBins.Group.route idx h) := by
        intro h x hx
        rw [hroute_plain idx h]
        exact ⟨(mem_filter_iff.mp hx).2, trivial⟩
      have hupd_T : ∀ h : Fin q,
          Reentry.Paired.History (Reentry.routeOf k) Prod.fst w (T_idx h) (j + 1)
            (M_j h * Reentry.Paired.ChainHistory.price (g_j h) u j
              (Reentry.ChainBins.Group.route idx h))
            ((g_j h).after j (Reentry.ChainBins.Group.route idx h) true) :=
        fun h => Reentry.Paired.ChainHistory.update hu hw (fun x _ => hp x) hj
          (hold_j h) (hog_j h) (filter_subset_iff _) (hne_T h) (hmatch_T h)
      have hog_T : ∀ h : Fin q,
          Reentry.Paired.ChainHistory.ordinary
            ((g_j h).after j (Reentry.ChainBins.Group.route idx h) true) := by
        intro h
        rw [hroute_plain idx h]
        exact Reentry.Paired.ChainHistory.preserve (hog_j h) j _
      have hkind_T : (fun h =>
          Reentry.Paired.ChainHistory.kind (j + 1)
            ((g_j h).after j (Reentry.ChainBins.Group.route idx h) true)) =
          (fun h => Reentry.Paired.ChainHistory.stepKind (s_kind h)
            (Reentry.ChainBins.Group.route idx h)) := by
        funext h
        obtain ⟨x₀, hx₀⟩ := hne_T h
        exact Reentry.Paired.ChainHistory.kindUpdate (hold_j h)
          ((mem_filter_iff.mp hx₀).1) (hmatch_T h x₀ hx₀)
      have hlater := qGood_next T_idx
        (fun h => M_j h * Reentry.Paired.ChainHistory.price (g_j h) u j
          (Reentry.ChainBins.Group.route idx h))
        hupd_T hog_T
      rw [hkind_T] at hlater
      -- Apply `stripSplit` + `ChainBins.fiber` at block `j`, lane `0`
      have hval_j : (∑ a ∈ Fintype.piFinset T_idx,
          Reentry.value (Reentry.routeOf k) v U a j 0) ≤
          ((∏ h : Fin q, M_j h) *
            (∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
              (Reentry.ChainBins.Group.route idx h))) *
          Reentry.ChainBins.Group.weight j 0 s_kind (F_scal (j + 1))
            (Reentry.ChainBins.Group.route idx) := by
        have hev_a : ∀ a : Fin q → Reentry.Core k,
            Reentry.value (Reentry.routeOf k) v U a j 0 =
              (∑ z_j : Fin q → Fin (Paths.radix j),
                Reentry.ChainBins.bill (Reentry.routeOf k) v U ⟨j, hj⟩ 0 a z_j) /
              (Paths.radix j : ℚ) ^ q := by
          intro a
          have hs := Reentry.stripSplit (⟨j, hj⟩ : Fin 11)
              (Reentry.score (Reentry.routeOf k ∘ a) v (U a).m (U a).d (U a).x j 0)
          rw [Fintype.card_fin] at hs
          exact hs
        simp_rw [hev_a]
        rw [← Finset.sum_div, Finset.sum_comm]
        unfold Reentry.ChainBins.Group.weight
        rw [Fintype.card_fin, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [Finset.mul_sum, ← Finset.prod_mul_distrib]
        refine Finset.sum_le_sum fun z_j _ => ?_
        exact Reentry.ChainBins.fiber (Fintype.piFinset T_idx) U ⟨j, hj⟩ 0 z_j _ _
          (fun a ha h => (mem_filter_iff.mp (Fintype.mem_piFinset.mp ha h)).2) hlater
      have hprice_le_tariff :
          (∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
            (Reentry.ChainBins.Group.route idx h)) ≤
          ∏ h : Fin q, Reentry.ChainBins.tariff u j (t_prof h) (s_kind h)
            (Reentry.ChainBins.Group.route idx h) := by
        refine Finset.prod_le_prod (fun h _ => Reentry.Paired.ChainHistory.pricePos ..) fun h _ => ?_
        unfold Reentry.Paired.ChainHistory.price Reentry.ChainBins.tariff
        split_ifs
        · exact le_rfl
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ht_prof h _) (Nat.cast_nonneg _)) (by norm_num)
      refine (Finset.sum_le_sum ha_le).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hval_j hP_nn).trans ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprice_le_tariff hwt_nn)
          (Finset.prod_nonneg fun h _ => hMj_nn h))
        hP_nn
    · obtain ⟨h₀, hh₀⟩ := Classical.not_forall.mp hne_T
      rw [Finset.not_nonempty_iff_eq_empty] at hh₀
      have hemp : Fintype.piFinset T_idx = ∅ := by
        ext a
        simp only [Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
        intro hall
        have := hall h₀
        rw [hh₀] at this
        exact Finset.notMem_empty _ this
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg
        (mul_nonneg hP_nn (Finset.prod_nonneg fun h _ => hMj_nn h))
        (mul_nonneg
          (Finset.prod_nonneg fun h _ => Reentry.ChainBins.Group.tariffPos ..)
          hwt_nn)
  -- Sum over `idx ∈ sector`, apply `scaleBill`, `dropPrice`, `fullRadius_of_cellScalar`, and `ρ^(n_j)`
  refine (Finset.sum_le_sum hper_idx).trans ?_
  rw [← Finset.mul_sum]
  change ((∏ b : Fin j, blockLinProb b.val (Rp b)) * (∏ h : Fin q, M_j h)) *
      Reentry.ChainBins.Group.bill u j s_kind t_prof (F_scal (j + 1)) 0 A W L ≤ _
  have hscale := Reentry.ChainBins.Group.scaleBill u j s_kind t_prof (F_scal (j + 1))
    (hrec.nz (j + 1) hj) 0 A W L
  have hdrop := Reentry.ChainBins.Spill.dropPrice (by norm_num : (1 : ℚ) ≤ 111 / 100)
    (fun idx _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
    (G := F_scal (j + 1)) (fun _ _ => le_rfl)
    u j s_kind 0 t_prof A W L (decide (st_j.k + m ≤ 28))
  have hkm28 : st_j.k + m ≤ 28 := by
    have hbal := Uniform2754.Small.sizes s_kind
    rw [Fintype.card_fin] at hbal
    have ha_le : A.card ≤ Uniform2754.Small.size s_kind .free := Finset.card_le_card hA
    have hw_le : W.card ≤ Uniform2754.Small.size s_kind .older := Finset.card_le_card hW
    have hl_le : L.card ≤ Uniform2754.Small.size s_kind .fresh := Finset.card_le_card hL
    have hk_eq : st_j.k = Uniform2754.Small.size s_kind .center := rfl
    dsimp only [m]
    omega
  have hk8 : Uniform2754.Small.size s_kind .center ≤ 8 := (validPrefix_k_le_eight hvp).1
  have hrad := fullRadius_of_cellScalar hlow hq28 hcell hj s_kind hk8 A W L hA hW hL
  change Reentry.ChainBins.Spill.scalarBill u j s_kind A W L (111 / 100) _
      (decide (st_j.k + m ≤ 28)) ≤ (rad j st_j.k m : ℚ) / (2 : ℚ) ^ 244 at hrad
  have hup_nn : 0 ≤ Reentry.ChainBins.Spill.uplift A.card W.card L.card := by
    unfold Reentry.ChainBins.Spill.uplift; split_ifs <;> norm_num
  have haf_nn : 0 ≤ Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card := by
    unfold Reentry.ChainBins.Spill.afterFee; positivity
  have hbill_le :
      Reentry.ChainBins.Group.bill u j s_kind t_prof (F_scal (j + 1)) 0 A W L ≤
        Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
          Reentry.ChainBins.Spill.uplift A.card W.card L.card *
          ((rad j st_j.k m : ℚ) / (2 : ℚ) ^ 244) *
          Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card := by
    refine hscale.trans ?_
    refine (mul_le_mul_of_nonneg_left hdrop (Reentry.ChainBins.Group.scalarPos ..)).trans ?_
    have h1 : Reentry.ChainBins.Spill.uplift A.card W.card L.card *
        Reentry.ChainBins.Spill.scalarBill u j s_kind A W L (111 / 100) _
          (decide (st_j.k + m ≤ 28)) *
        Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card ≤
      Reentry.ChainBins.Spill.uplift A.card W.card L.card *
        ((rad j st_j.k m : ℚ) / (2 : ℚ) ^ 244) *
        Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad hup_nn) haf_nn
    refine (mul_le_mul_of_nonneg_left h1 (Reentry.ChainBins.Group.scalarPos ..)).trans
      (le_of_eq (by ring))
  have hPM_nn : 0 ≤ (∏ b : Fin j, blockLinProb b.val (Rp b)) * (∏ h : Fin q, M_j h) :=
    mul_nonneg (Finset.prod_nonneg fun b _ => blockLinProb_nonneg b.val (Rp b))
      (Finset.prod_nonneg fun h _ => hMj_nn h)
  have hC_nn : 0 ≤ Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
      Reentry.ChainBins.Spill.uplift A.card W.card L.card *
      ((rad j st_j.k m : ℚ) / (2 : ℚ) ^ 244) *
      Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (Reentry.ChainBins.Group.scalarPos ..) hup_nn)
        (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
      haf_nn
  have hrho_1 := one_le_prefix_rho_drop hj.le K Rp
  rw [prefixApply_const u hq2 hq28 K Rp hvp _ r]
  unfold prefixFactor
  refine (mul_le_mul_of_nonneg_left hbill_le hPM_nn).trans ?_
  calc ((∏ b : Fin j, blockLinProb b.val (Rp b)) * (∏ h : Fin q, M_j h)) *
          (Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
            Reentry.ChainBins.Spill.uplift A.card W.card L.card *
            ((rad j st_j.k m : ℚ) / (2 : ℚ) ^ 244) *
            Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card)
      = ((∏ b : Fin j, blockLinProb b.val (Rp b)) * (∏ h : Fin q, M_j h) *
          (Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
            Reentry.ChainBins.Spill.uplift A.card W.card L.card *
            ((rad j st_j.k m : ℚ) / (2 : ℚ) ^ 244) *
            Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card)) * 1 := by ring
    _ ≤ ((∏ b : Fin j, blockLinProb b.val (Rp b)) * (∏ h : Fin q, M_j h) *
          (Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
            Reentry.ChainBins.Spill.uplift A.card W.card L.card *
            ((rad j st_j.k m : ℚ) / (2 : ℚ) ^ 244) *
            Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card)) *
        (((39 : ℚ) / 40) ^ (q - K.card) *
          (∏ b : Fin j,
            rho ^ (Finset.univ.filter fun h : Fin q =>
              Reentry.Paired.ChainHistory.kind b.val (recStatus K R₀ b.val h) ≠ .center ∧
                Rp b h ≠ .dark).card) *
          rho ^ n_j) :=
        mul_le_mul_of_nonneg_left hrho_1 (mul_nonneg hPM_nn hC_nn)
    _ = _ := by ring

/-! ### Section 4: Retained-Sector Step Bound, `rawOffersExact` Evaluation, and Backward Tree Induction -/

theorem scaleBill_gen {H : Type} [Fintype H] [DecidableEq H]
    (u b : ℕ) (s : H → Reentry.Paired.ChainHistory.Kind) (t : H → Fin 4)
    (W_fn : (H → Reentry.Paired.Choice) → ℚ) (hW_nn : ∀ r, 0 ≤ W_fn r)
    (A W L : Finset H) :
    (∑ k ∈ Reentry.ChainBins.Group.sector u b s A W L,
      (∏ j, Reentry.ChainBins.tariff u b (t j) (s j)
        (Reentry.ChainBins.Group.route k j)) * W_fn (Reentry.ChainBins.Group.route k)) ≤
    Reentry.ChainBins.Group.scalar u b A.card W.card L.card *
      ∑ k ∈ Reentry.ChainBins.Group.sector u b s A W L,
        (∏ j, Reentry.ChainBins.Group.localCost
          (Reentry.ChainBins.Group.spikeW A.card W.card L.card)
          (Reentry.ChainBins.Group.spikeH L.card)
          (t j) (s j) (Reentry.ChainBins.Group.route k j)) *
        W_fn (Reentry.ChainBins.Group.route k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨e, f, g⟩ := (mem_filter_iff.mp hk).2
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hW_nn _)
  have hp := Finset.prod_le_prod (s := Finset.univ)
    (fun j _ => Reentry.ChainBins.Group.tariffPos u b (t j) (s j)
      (Reentry.ChainBins.Group.route k j))
    (fun j _ => Reentry.ChainBins.Group.localBound u b
      (Reentry.ChainBins.Group.spikeW A.card W.card L.card)
      (Reentry.ChainBins.Group.spikeH L.card) (t j) (s j)
      (Reentry.ChainBins.Group.route k j))
  rw [Finset.prod_mul_distrib, Reentry.ChainBins.Group.productCharge, e, f, g] at hp
  exact hp

theorem oneProfile_gen {H : Type} [Fintype H] [DecidableEq H]
    (u b : ℕ) (s : H → Reentry.Paired.ChainHistory.Kind) (t : H → Fin 4)
    (W_fn : (H → Reentry.Paired.Choice) → ℚ) (A W L : Finset H) :
    ∃ d : Fin 4,
      (∑ k ∈ Reentry.ChainBins.Group.sector u b s A W L,
        (∏ j, Reentry.ChainBins.Group.localCost
          (Reentry.ChainBins.Group.spikeW A.card W.card L.card)
          (Reentry.ChainBins.Group.spikeH L.card)
          (t j) (s j) (Reentry.ChainBins.Group.route k j)) *
        W_fn (Reentry.ChainBins.Group.route k)) =
      ∑ k ∈ Reentry.ChainBins.Group.sector u b s A W L,
        (∏ j, Reentry.ChainBins.Group.localCost
          (Reentry.ChainBins.Group.spikeW A.card W.card L.card)
          (Reentry.ChainBins.Group.spikeH L.card)
          d (s j) (Reentry.ChainBins.Group.route k j)) *
        W_fn (Reentry.ChainBins.Group.route k) := by
  have hchoose : ∃ d : Fin 4, L.card = 1 → ∀ j ∈ L, t j = d := by
    by_cases h1 : L.card = 1
    · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨t j₀, by simp⟩
    · exact ⟨0, fun z => (h1 z).elim⟩
  obtain ⟨d, hd⟩ := hchoose
  refine ⟨d, Finset.sum_congr rfl fun k hk => ?_⟩
  apply congrArg (· * W_fn (Reentry.ChainBins.Group.route k))
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hf : s j = .fresh
  · by_cases hn : (Reentry.ChainBins.Group.route k j).shape = .dark
    · simp [Reentry.ChainBins.Group.localCost, hn]
    · by_cases h1 : L.card = 1
      · have hm : j ∈ L := by
          rw [← (mem_filter_iff.mp hk).2.2.2]
          simp [Reentry.ChainBins.Group.active, Reentry.ChainBins.Group.pool, hf, hn]
        rw [hd h1 j hm]
      · simp [hf, Reentry.ChainBins.Group.localCost, Reentry.ChainBins.Group.normalizedRate,
          Reentry.ChainBins.Group.spikeH, h1]
  · cases es : s j <;>
      simp [Reentry.ChainBins.Group.localCost, Reentry.ChainBins.Group.normalizedRate]
    exact (hf es).elim

theorem kind_after_ordStatus {j : ℕ} (o : OrdStatus j) {rn : Reentry.Run}
    (hv : rn.valid)
    (hcen : Reentry.Paired.ChainHistory.kind j o.toStatus = .center → rn ≠ .dark) :
    Reentry.Paired.ChainHistory.kind (j + 1) (o.toStatus.after j (.plain rn) true) =
      Reentry.Paired.ChainHistory.stepKind (Reentry.Paired.ChainHistory.kind j o.toStatus) (.plain rn) := by
  have hsh : (Reentry.Paired.Choice.plain rn).shape = rn := rfl
  rw [Reentry.Paired.Status.after, Reentry.Paired.ChainHistory.stepKind, hsh]
  by_cases hd : rn = .dark
  · rw [if_pos hd, if_pos hd]
    rcases o with _ | (⟨⟩ | ⟨a, i, r2⟩)
    · exact (hcen rfl hd).elim
    · rfl
    · have ha_lt : a.val < j := a.isLt
      change Reentry.Paired.ChainHistory.ageKind (j + 1 - a.val) i.val (if r2 then 2 else 1) =
        Reentry.Paired.ChainHistory.shift
          (Reentry.Paired.ChainHistory.ageKind (j - a.val) i.val (if r2 then 2 else 1))
      simp only [Reentry.Paired.ChainHistory.ageKind, Reentry.Paired.ChainHistory.shift,
        Reentry.Paired.DeltaReturn.blocks]
      split_ifs <;> first | rfl | omega
  · rw [if_neg hd, if_neg hd]
    unfold Reentry.Paired.ChainHistory.output
    rw [hsh]
    by_cases hl : (rn.atSlot 3).live
    · rw [if_pos hl, if_pos hl]; rfl
    · rw [if_neg hl, if_neg hl]
      change Reentry.Paired.ChainHistory.ageKind (j + 1 - j) (rn.finalBit - 1)
          (Reentry.Paired.Choice.plain rn).radius = _
      simp only [Reentry.Paired.ChainHistory.ageKind, Reentry.Paired.DeltaReturn.blocks,
        show j + 1 - j = 1 by omega]
      split_ifs <;> first | rfl | omega

theorem state_dest_eq_nextState {H : Type} [Fintype H] [DecidableEq H]
    {u b : ℕ} {s : H → Reentry.Paired.ChainHistory.Kind} {A W L : Finset H}
    (hA : A ⊆ Reentry.ChainBins.Group.pool s .free)
    (hW : W ⊆ Reentry.ChainBins.Group.pool s .older)
    (hL : L ⊆ Reentry.ChainBins.Group.pool s .fresh)
    (pk : Reentry.ChainBins.Group.Pick u b s (Reentry.ChainBins.Group.roster s A W L)) :
    let st := ChainDetailed.state s
    let P := Reentry.ChainBins.Group.roster s A W L
    let m := A.card + W.card + L.card
    let ea := Uniform2754.ChainActive.counts pk .two
    let eb := Uniform2754.ChainActive.counts pk .one
    ChainDetailed.state (Reentry.ChainBins.Group.dest s P (Reentry.ChainBins.Group.emit pk)) =
      ⟨st.k + m - ea - eb, st.y + eb, ea, st.x, st.h - L.card⟩ := by
  intro st
  intro P
  intro m
  intro ea
  intro eb
  have hdest := Reentry.ChainBins.Group.destination hA hW hL
    (Reentry.ChainBins.Group.emit pk) (fun x => (pk x).property)
  have hbal := (Uniform2754.ChainActive.conservation pk).1
  have hP_card : Fintype.card ↥P = st.k + m := by
    rw [Fintype.card_coe, Reentry.ChainBins.Group.rosterCard hA hW hL]
    dsimp only [st, ChainDetailed.state, ChainCompact.End.asState, m]
    omega
  have hout_eq : ∀ c : Reentry.Paired.ChainHistory.Kind,
      Reentry.Paired.ChainHistory.population
        (fun x : ↥P => Reentry.Paired.ChainHistory.output (Reentry.ChainBins.Group.emit pk x)) c =
      Uniform2754.ChainActive.counts pk c := fun _ => rfl
  unfold ChainDetailed.state
  rw [hdest]
  unfold ChainCompact.End.asState Reentry.ChainBins.Group.advance
  have hcen_eq : Uniform2754.ChainActive.counts pk .center = st.k + m - ea - eb := by
    have hc : (Reentry.ChainBins.Group.roster s A W L).card = st.k + m := by
      rw [← Fintype.card_coe]; exact hP_card
    have := hbal
    dsimp only [ea, eb]
    omega
  rw [show (Reentry.Paired.ChainHistory.population fun j =>
      Reentry.Paired.ChainHistory.output (Reentry.ChainBins.Group.emit pk j)) =
      Uniform2754.ChainActive.counts pk from rfl, hcen_eq]
  try rfl

end StepsR
end
end Uniform2754.ChainDetailed.Product
