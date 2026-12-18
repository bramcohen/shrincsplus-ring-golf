import Uniform2754HighEndpointReturnEach
import Uniform2754HighEndpointClassEightSwap
import Uniform2754HighEndpointLink
/-!
Class 8 (and every class) at span 11 priced by the review's three-term sum (danieljperry-c1, D1 endpoints).

`ClassEightSwap.classEightPriceEnd` / `Full.classEightPriceSharp` feed `priceOn` the
`bySizeBound` input, which charges size `m` at the trimmed degree `m - 2`.  Here that input is
replaced, per population, by

* `bySizeSplit`: size `m` = no-return part + return part;
* `bySizeNoReturn` (c = 0): the no-return part at the full degree `m`, with the template count
  bounded by `coverCount 0 m` (`templatesAlias` at c = 0);
* `returnBound` (c = 1, 2): the return part at degree `m - c`, weight `coverCount c (m-c)/1024^c`
  (the (RD) chain: `Population.eachR`).

`Population.sizeReview` is the per-population size-`m` bound; `classReviewPrice cl` is the cell
price of class `cl` at span 11, and `classReview_le cl` puts it in the exact shape of
`Link.reviewProjected` at `sz = cl + 3` with target `T = 1` and moment row `M` bounding
`unitCap · avg Σ P(history) · orderedCost(unit, d)` (the population `price` without its factor 2;
the review's `markDouble` carries that 2, exactly as `sizeFactor` does).  `classReviewCell cl` is
the composite in `physCost` form at dates `j ≤ 34`, and `reviewScale` moves the cell weight onto
the moment row, so `ProjectedSound` at a span-11 cell of any class 0..8 reduces to the row
inequality `cellWeight · M d ≤ T · M_review d` for `d ≤ n`.  The class is free: the review's
c = 0, 1, 2 terms at sizes below 11 are the same lemma (`markDouble = sizeFactor = 1` there).

Conditions: `n ≤ 77` (so every degree `≤ n` has `coverCount = coeff` via `dpAgrees_table`),
`j + 11 ≤ 46` and span 11.  Degrees above `n` contribute nothing (`orderedCost` vanishes there),
which is what lets size `n + 2 = 79` through without the `m < 79` of `returnPart`.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

abbrev genC := _root_.Uniform2754.EndCoverWired.genCount
abbrev markD := _root_.Uniform2754.EndMarker.markDouble

variable {n j : ℕ} {k : Fin 3} {x : Ticket}

theorem coefNN (c d : ℕ) : 0 ≤ (genC c d : ℚ) * markD c d / 1024^c :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)

/-- The prefix mass of a population at degree `d`: `price` without its factor 2. -/
def Population.mass (v : Population k n j x) (d : ℕ) : ℚ :=
  probability (history v.H) * orderedCost univ v.unit d

theorem ocZero (rate : Fin n → ℚ) {d : ℕ} (h : n < d) : orderedCost univ rate d = 0 := by
  unfold orderedCost subsetCost
  rw [powersetCard_eq_empty.mpr (by simpa using h), sum_empty, mul_zero]

theorem wtZero : ∀ g : List Cover.Tile, _root_.Uniform2754.EndCoverDP.Pack.wt 0 g = 1
  | [] => rfl
  | z :: g => by
      rw [_root_.Uniform2754.EndCoverDP.Pack.wt_cons]
      simp [_root_.Uniform2754.EndCoverDP.Pack.wtCons, wtZero g]

theorem templatesZero (m : ℕ) (hm : m < 2048) :
    (templates 11 m).card ≤ _root_.Uniform2754.EndCoverDP.coverCount 0 m := by
  have := _root_.Uniform2754.EndCoverDP.Pack.templatesAlias 0 m (Nat.zero_le _) hm
  simpa [wtZero] using this

/-- One term: any `Q ≤ P(history)·S` at degree `d` with the cover count is at most the review's
term with `genCount`, the cover count and `genCount` agreeing on every degree that carries mass. -/
theorem termLe (v : Population k n j x) (hn : n ≤ 77) (c d : ℕ) (hc : c ≤ 2) (Q S : ℚ)
    (hQ : Q ≤ probability (history v.H) * S) :
    Q * orderedCost univ v.unit d *
        ((_root_.Uniform2754.EndCoverDP.coverCount c d : ℚ) / 1024^c) ≤
      (genC c d : ℚ) * S / 1024^c * v.mass d := by
  by_cases hd : d ≤ n
  · rw [show genC c d = _root_.Uniform2754.EndCoverDP.coverCount c d from
      _root_.Uniform2754.EndCoverWired.genCount_eq_coverCount hc (by omega)]
    unfold Population.mass
    have oc : 0 ≤ orderedCost univ v.unit d := by
      unfold orderedCost subsetCost
      exact mul_nonneg (by positivity)
        (sum_nonneg (fun _ _ => prod_nonneg (fun a _ => v.unitNN a)))
    have K : 0 ≤ (_root_.Uniform2754.EndCoverDP.coverCount c d : ℚ) / 1024^c :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    calc Q * orderedCost univ v.unit d *
          ((_root_.Uniform2754.EndCoverDP.coverCount c d : ℚ) / 1024^c)
        = ((_root_.Uniform2754.EndCoverDP.coverCount c d : ℚ) / 1024^c *
            orderedCost univ v.unit d) * Q := by ring
      _ ≤ ((_root_.Uniform2754.EndCoverDP.coverCount c d : ℚ) / 1024^c *
            orderedCost univ v.unit d) * (probability (history v.H) * S) :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg K oc)
      _ = _ := by ring
  · unfold Population.mass
    rw [ocZero _ (show n < d by omega)]
    simp only [mul_zero, zero_mul, le_refl]

/-- **Size `m` for one population, the review's three terms.**  At span 11, `n ≤ 77`. -/
theorem Population.sizeReview (v : Population k n j x) (last : j+11 ≤ 46) (hn : n ≤ 77)
    (m : ℕ) (hm2 : 2 ≤ m) (hm : m < 2048) :
    probability (bySize k x j 11 m (history v.H)) ≤
      ∑ c ∈ range 3, (genC c (m-c) : ℚ) * markD c (m-c) / 1024^c * v.mass (m-c) := by
  have md : ∀ c ≤ m, (markD c (m-c) : ℚ) = sizeFactor m := by
    intro c hc
    unfold markD _root_.Uniform2754.EndMarker.markDouble sizeFactor
    rw [show c + (m-c) = m by omega]
    split_ifs <;> norm_num
  have Qnn : 0 ≤ probability (history v.H) * sizeFactor m :=
    mul_nonneg (probNN _) (by unfold sizeFactor; split <;> norm_num)
  have nr := bySizeNoReturn k x (i:=j) (m:=m) _ Qnn (history v.H) v.unit (le_refl 11)
    (fun b xs hb e len => by
      have := v.upper (le_refl _) last hb e xs (fun _ h => h)
      rwa [len] at this) v.unitNN
  have r := returnBound k x (m:=m) (i:=j) _ Qnn (history v.H) v.unit v.unitNN hm hm2
    (fun b xs hb e len => by
      have := v.eachR last hb e
      rwa [len] at this)
  have hI : (Icc 1 2 : Finset ℕ) = {1, 2} := by ext a; simp; omega
  rw [hI, sum_pair (by norm_num)] at r
  have oc : 0 ≤ orderedCost univ v.unit m := by
    unfold orderedCost subsetCost
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => prod_nonneg (fun a _ => v.unitNN a)))
  have t0 : ((templates 11 m).card : ℚ) * (probability (history v.H) * sizeFactor m *
      orderedCost univ v.unit m) ≤
      probability (history v.H) * sizeFactor m * orderedCost univ v.unit (m-0) *
        ((_root_.Uniform2754.EndCoverDP.coverCount 0 (m-0) : ℚ) / 1024^0) := by
    rw [Nat.sub_zero, pow_zero, div_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (templatesZero m hm)) (mul_nonneg Qnn oc)
  refine (bySizeSplit k x (history v.H)).trans ((add_le_add (nr.trans t0) r).trans ?_)
  rw [sum_range_succ, sum_range_succ, sum_range_one, md 0 (by omega), md 1 (by omega),
    md 2 (by omega), add_assoc]
  exact add_le_add (termLe v hn 0 (m-0) (by norm_num) _ _ le_rfl)
    (add_le_add (termLe v hn 1 (m-1) (by norm_num) _ _ le_rfl)
      (termLe v hn 2 (m-2) (by norm_num) _ _ le_rfl))

theorem sizesFacts (cl : Fin 9) {m : ℕ} (hm : m ∈ sizes n 11 cl) :
    3 ≤ m ∧ m ≤ n+2 ∧ min 11 m = cl.val + 3 := by
  unfold sizes at hm
  obtain ⟨h1, h2, _⟩ := mem_filter.mp hm
  have r := mem_Icc.mp h1
  have := congrArg Fin.val h2
  have cl9 := cl.isLt
  simp [classOf] at this
  omega

/-- The cell bill of the review for class `cl` at span 11, before the leaf factor is relaxed. -/
def classReview (cl : Fin 9) (n j : ℕ) (M : ℕ → ℚ) : ℚ :=
  (∑ m ∈ sizes n 11 cl, ∑ c ∈ range 3,
    if m - c ≤ n then (genC c (m-c) : ℚ) * markD c (m-c) / 1024^c * M (m-c) else 0) *
    leafFactor n (j+1)

variable {I : Type}

/-- **Class 8 at span 11, the review's three-term price.**  Replaces the `bySizeBound` (trimmed
degree `m - 2`) input of `priceOn` with `bySizeSplit` + `bySizeNoReturn` + the (RD) return part. -/
theorem classReviewPrice (cl : Fin 9) (hn : n ≤ 77) (last : j + 11 ≤ 46) (h : ℕ) (hh : h ≤ 11)
    (e : h = 11)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).mass d) ≤ M d) :
    occurrenceCost (completeClass j h hh cl) k n ≤ classReview cl n j M := by
  subst e
  let coef := fun (c m : ℕ) => (genC c (m-c) : ℚ) * markD c (m-c) / 1024^c
  have coefNN : ∀ c m, 0 ≤ coef c m := fun c m => coefNN c (m-c)
  let F := fun (x : Ticket) (m : ℕ) => ∑ c ∈ range 3, coef c m * ∑ a ∈ s x, (v x a).mass (m-c)
  have pay : ∀ x m, m ∈ sizes n 11 cl →
      probability (bySize k x j 11 m (prior (n:=n) k j x)) ≤ F x m := by
    intro x m hm
    have sf := sizesFacts cl hm
    refine (bucketUnion _ (s x) (fun a => bySize k x j 11 m (history (v x a).H))
      (fun a => ∑ c ∈ range 3, coef c m * (v x a).mass (m-c)) ?_
      (fun a _ => (v x a).sizeReview last hn m (by omega) (by omega))).trans (le_of_eq ?_)
    · rintro b ⟨pb, xs, e, l⟩
      obtain ⟨a, ha, hb⟩ := cover x b pb
      exact ⟨a, ha, hb, xs, e, l⟩
    · rw [sum_comm]
      exact sum_congr rfl (fun c _ => (mul_sum ..).symm)
  refine (afterLeaf (by omega) hh cl observed (fun _ _ e => e.1.1.2) F pay).trans ?_
  unfold classReview
  rw [← mul_assoc, meanSum, mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  apply sum_le_sum
  intro m _
  show Load.unitCap k * avg (fun x => ∑ c ∈ range 3, coef c m * ∑ a ∈ s x, (v x a).mass (m-c)) ≤ _
  rw [meanSum, mul_sum]
  apply sum_le_sum
  intro c _
  rw [avgTimes, mul_left_comm]
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_left (upper _ hd) (coefNN c m)
  · have z : ∀ x, ∑ a ∈ s x, (v x a).mass (m-c) = 0 := by
      intro x
      apply sum_eq_zero
      intro a _
      unfold Population.mass
      rw [ocZero _ (show n < m-c by omega), mul_zero]
    simp [z, avg]

theorem reindex (cl : Fin 9) (c : ℕ) (hc : c ≤ 2) (f : ℕ → ℚ) (hf : ∀ kk ≤ n, 0 ≤ f kk) :
    ∑ m ∈ sizes n 11 cl, (if m - c ≤ n then f (m-c) else 0) ≤
      ∑ kk ∈ range (n+1), if min 11 (c+kk) = cl.val + 3 then f kk else 0 := by
  rw [← sum_filter, ← sum_filter]
  rw [← sum_image (g := fun m => m - c) (s := (sizes n 11 cl).filter (fun m => m - c ≤ n)) (f := f)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro kk hk
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      obtain ⟨hs, hd⟩ := mem_filter.mp hm
      have := sizesFacts cl hs
      simp only [mem_filter, mem_range]
      omega
    · intro kk hk _
      exact hf kk (by simp only [mem_filter, mem_range] at hk; omega)
  · intro a ha b hb q
    have := sizesFacts cl (mem_filter.mp ha).1
    have := sizesFacts cl (mem_filter.mp hb).1
    simp only at q
    omega

/-- **The class-8 obligation in the review's shape**: `Link.reviewProjected` at class 8
(`sz = 11`) with target 1 and moment row `M`. -/
theorem classReview_le (cl : Fin 9) (M : ℕ → ℚ) (hM : ∀ d ≤ n, 0 ≤ M d) :
    classReview cl n j M ≤
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
        1 M n j (cl.val + 3) := by
  unfold classReview
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
  rw [one_mul]
  set L : ℚ := (2 * n : ℚ) / 2 ^ min 11 (45 - j)
  have hL : leafFactor n (j+1) ≤ L := by
    unfold leafFactor
    rw [show 46 - (j+1) = 45 - j by omega]
    exact min_le_right _ _
  have Lnn : 0 ≤ L := by positivity
  have Snn : 0 ≤ ∑ m ∈ sizes n 11 cl, ∑ c ∈ range 3,
      (if m - c ≤ n then (genC c (m-c) : ℚ) * markD c (m-c) / 1024^c * M (m-c) else 0) := by
    apply sum_nonneg; intro m _; apply sum_nonneg; intro c _
    split_ifs with hd
    · exact mul_nonneg (coefNN _ _) (hM _ hd)
    · exact le_rfl
  refine (mul_le_mul_of_nonneg_left hL Snn).trans ?_
  rw [sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro c hc
  have hc2 : c ≤ 2 := by simp at hc; omega
  let f := fun kk : ℕ => (genC c kk : ℚ) * markD c kk / 1024^c * M kk * L
  refine le_trans (le_of_eq ?_) ((reindex (n:=n) cl c hc2 f ?_).trans (le_of_eq ?_))
  · apply sum_congr rfl; intro m _; split_ifs <;> simp only [f, zero_mul]
  · intro kk hk
    exact mul_nonneg (mul_nonneg (coefNN _ _) (hM _ hk)) Lnn
  · apply sum_congr rfl; intro kk _; split_ifs
    · simp only [f, genC, markD]; ring
    · rfl

/-- **The class-8 cell, `physCost` form**: span `min 11 (45-j)` at dates `j ≤ 34`. -/
theorem classReviewCell (cl : Fin 9) (hn : n ≤ 77) (hj : j ≤ 34)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).mass d) ≤ M d)
    (hM : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j (min 11 (45 - j)) (min_le_left ..) cl) k n ≤
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
        1 M n j (cl.val + 3) :=
  (classReviewPrice cl hn (by omega) _ _ (by omega) s v cover M upper).trans
    (classReview_le cl M hM)

/-- Moving the cell weight onto the moment row: if `w · M d ≤ T · M' d` on `d ≤ n`, the review
price with target 1 and row `M`, scaled by `w`, is at most the review price with `T`, `M'`. -/
theorem reviewScale (w T : ℚ) (M M' : ℕ → ℚ) (sz : ℕ)
    (h : ∀ d ≤ n, w * M d ≤ T * M' d) :
    w * _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
        1 M n j sz ≤
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
        T M' n j sz := by
  unfold _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
  rw [one_mul, mul_sum, mul_sum]
  apply sum_le_sum; intro c _
  rw [mul_sum, mul_sum]
  apply sum_le_sum; intro kk hk
  have hk' : kk ≤ n := by simp at hk; omega
  split_ifs
  · have g : 0 ≤ (genC c kk : ℚ) * ((2 * n : ℚ) / 2 ^ min 11 (45 - j)) * markD c kk / 1024^c :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _))
        (pow_nonneg (by norm_num) _)
    calc w * ((genC c kk : ℚ) * M kk * ((2 * n : ℚ) / 2 ^ min 11 (45 - j)) * markD c kk / 1024^c)
        = (w * M kk) * ((genC c kk : ℚ) * ((2 * n : ℚ) / 2 ^ min 11 (45 - j)) * markD c kk / 1024^c) := by
          simp only [genC, markD]; ring
      _ ≤ (T * M' kk) * ((genC c kk : ℚ) * ((2 * n : ℚ) / 2 ^ min 11 (45 - j)) * markD c kk / 1024^c) :=
          mul_le_mul_of_nonneg_right (h kk hk') g
      _ = _ := by simp only [genC, markD]; ring
  · simp only [mul_zero, le_refl]

/-- Class 8, the case `ClassEightSwap` priced with the trimmed degree. -/
theorem classEightReviewCell (hn : n ≤ 77) (hj : j ≤ 34)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).mass d) ≤ M d)
    (hM : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j (min 11 (45 - j)) (min_le_left ..) 8) k n ≤
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.reviewProjected
        1 M n j 11 :=
  classReviewCell 8 hn hj s v cover M upper hM

#print axioms coefNN
#print axioms ocZero
#print axioms wtZero
#print axioms templatesZero
#print axioms termLe
#print axioms Population.sizeReview
#print axioms sizesFacts
#print axioms classReviewPrice
#print axioms reindex
#print axioms classReview_le
#print axioms classReviewCell
#print axioms reviewScale
#print axioms classEightReviewCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
