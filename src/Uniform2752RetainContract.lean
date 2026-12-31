import Uniform2752RetainFee

/-! RetainGrouped2752, "Contracting the price": the grouped row is at most the contracted row.
The contracted row is the grouped row with `response` replaced by `responseC`, the fee contraction
of RetainGrouped in which, for K ≥ 5 or h ≥ 6, the front coefficients are replaced by their maxima
over first masks at this K and the rear coefficients by their maxima over second masks and all
count keys limitOf q h' (h' ≤ q). Regions (and so the two high flags) stay separate and every
product keeps its own degree. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option exponentiation.threshold 65536

open Tight.Bulk.Joint2752 (jointTable zRow)

/-- Front coefficient maximum over first masks at count K. -/
def frontMax (q : ℕ) (d : Fin 4) (K : ℕ) (reg : Region) (r i : ℕ) : ℚ :=
  (first d).fold max 0 fun m => (sharedRaw.expand.P q d K m reg r).coeff i

/-- Rear coefficient maximum over second masks and every count key at load q. -/
def rearMax (q : ℕ) (d : Fin 4) (reg : Region) (s r i : ℕ) : ℚ :=
  ((univ : Finset Mask) ×ˢ range (q+1)).fold max 0
    fun x => (sharedRaw.expand.T q d (limitOf q x.2) x.1 reg s r).coeff i

/-- The coarse fee: one lane, independent of both masks. -/
def feeMax (q : ℕ) (d : Fin 4) (K s p y : ℕ) : ℚ :=
  (p.factorial : ℚ) * ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
    ∑ x ∈ antidiagonal ((q+1)*p+y), frontMax q d K reg r x.1 * rearMax q d reg s r x.2

theorem fee_le_feeMax (q : ℕ) (d : Fin 4) {m : Mask} (hm : m ∈ first d) (v : Mask)
    (K h s p y : ℕ) (hh : h ≤ q) : fee q d m v K h s p y ≤ feeMax q d K s p y := by
  unfold fee feeMax
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun reg _ => sum_le_sum fun r _ => ?_)
    (Nat.cast_nonneg _)
  rw [coeff_mul]
  refine sum_le_sum fun x _ => mul_le_mul ?_ ?_ (sharedT_nonneg ..) ?_
  · exact (Finset.le_fold_max _).mpr (Or.inr ⟨m, hm, le_rfl⟩)
  · exact (Finset.le_fold_max _).mpr (Or.inr ⟨(v, h), mem_product.mpr ⟨mem_univ _,
      mem_range.mpr (Nat.lt_succ_of_le hh)⟩, le_rfl⟩)
  · exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)

theorem feeMax_nonneg (q : ℕ) (d : Fin 4) (K s p y : ℕ) : 0 ≤ feeMax q d K s p y := by
  unfold feeMax
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun reg _ => sum_nonneg fun r _ =>
    sum_nonneg fun x _ => mul_nonneg ?_ ?_)
  · exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)
  · exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)

/-- The fee used by the contraction: coarse if K ≥ 5 or h ≥ 6 (and h ≤ q), else fine. -/
def feeC (q : ℕ) (d : Fin 4) (m v : Mask) (K h s p y : ℕ) : ℚ :=
  if (5 ≤ K ∨ 6 ≤ h) ∧ h ≤ q then feeMax q d K s p y else fee q d m v K h s p y

theorem fee_le_feeC (q : ℕ) (d : Fin 4) {m : Mask} (hm : m ∈ first d) (v : Mask)
    (K h s p y : ℕ) : fee q d m v K h s p y ≤ feeC q d m v K h s p y := by
  unfold feeC
  split_ifs with hc
  · exact fee_le_feeMax q d hm v K h s p y hc.2
  · exact le_rfl

/-- The contracted cell price: the fee contraction of RetainGrouped at one cell. -/
def responseC (q : ℕ) (d : Fin 4) (m v : Mask) (K j b c p l : ℕ) : ℚ :=
  ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * feeC q d m v K (j+b) s p y * thermal q K j b c p l s y

theorem response_le_responseC (q : ℕ) (d : Fin 4) {m : Mask} (hm : m ∈ first d) (v : Mask)
    (K j b c p l : ℕ) : response q d m v K j b c p l ≤ responseC q d m v K j b c p l := by
  rw [response_fee]
  unfold responseC
  refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (thermal_nonneg ..)
  exact mul_le_mul_of_nonneg_left (fee_le_feeC q d hm v _ _ s p y) (Nat.cast_nonneg _)

theorem peak_nonneg (f : ℕ → ℚ) (n : ℕ) : 0 ≤ peak f n := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => exact ih.trans (le_max_left _ _)

def billC (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : ℚ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1),
      peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      (∑ v : Mask, ∑ c ∈ range (j+b+1),
        peak (fun t => D v j b t c) b * responseC q d m v (k+n) j b c p l)
  else 0

theorem bill_le_billC (q : ℕ) (d : Fin 4) {m : Mask} (hm : m ∈ first d) (A : PairCharges)
    (D : EndCharges) (k n b p l : ℕ) : bill q d m A D k n b p l ≤ billC q d m A D k n b p l := by
  unfold bill billC
  split_ifs
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (peak_nonneg ..)
    refine sum_le_sum fun v _ => sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
      (peak_nonneg ..)
    exact response_le_responseC q d hm v _ _ _ _ _ _
  · exact le_rfl

def groupedC (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) (s : Marked) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    (picks N (s.base.two+s.base.three) (s.two+s.three) r : ℚ) *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (i+1), (picks i i s.one a : ℚ) *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) *
      billC q d m A D k n b (r-n+a-b) (i-a) / 2048^(r-n+a-b)

theorem grouped_le_groupedC (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) : grouped q d A D s ≤ groupedC q d A D s := by
  unfold grouped groupedC
  refine sum_le_sum fun m hm => sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _)
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun b _ => ?_
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (bill_le_billC q d hm A D _ _ _ _ _) (by positivity)

theorem prefix_mono {u q : ℕ} {A : PairCharges} {D : EndCharges} {V W : Marked → ℚ}
    (ac : Accounts u q A D) (hVW : ∀ s, Sound s q → V s ≤ W s)
    (p : ℕ) {s : Marked} (hs : Sound s q) :
    prefixPrice u q A V p s ≤ prefixPrice u q A W p s := by
  induction p generalizing s with
  | zero => exact hVW s hs
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1), by omega⟩
    rw [prefixPrice, prefixPrice]
    unfold ChainRim.pairedStep
    apply ChainRim.planOrder (currentPos ..) hs
    intro n t c r
    split
    · apply sum_le_sum
      intro j hj
      have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have nn (z) : 0 ≤ A b ∅ s.base.lit n t j z :=
        (le_max_left ..).trans (ac.safe b (by unfold b; simp; omega) ∅ _ _ _
          r.1 r.fit.2.1 _ jle z)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (ih (hs.advance r jle (by decide) (fun _ => rfl))) (nn false)
      · by_cases eq : j = s.base.lit+n
        · subst j
          simp only [ac.stop, zero_mul, le_refl]
        exact mul_le_mul_of_nonneg_left (ih (hs.advance r jle le_rfl (fun h => (eq h).elim))) (nn true)
    exact le_rfl

/-- The contracted row: `groupedRow` with the contracted cell price. -/
def contractedRow (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          let D := finalLane HistU16B8N1.catalogue (2^500)
          prefixPrice (Event.width k) q A (groupedC q d A D) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

theorem groupedRow_le (t : Fin 28) (lo : 3 ≤ t.val+1) : groupedRow t ≤ contractedRow t := by
  unfold groupedRow contractedRow
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  unfold rootMix
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases e : i = 0
  · simp only [e, if_true, le_refl]
  simp only [if_neg e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prefix_mono (ledger allRanks HistU16B8N1.checked (by positivity : 0 < 2^500)
    (Event.width k) (t.val+1) (by omega)) (fun s _ => grouped_le_groupedC (t.val+1) d _ _ s) 7
      (s := ⟨⟨i,0,0,0⟩,0,0,0⟩)
      (by simp [Sound, Counts.size, Nat.lt_succ_iff.mp (mem_range.mp hi)])

#print axioms grouped_le_groupedC
#print axioms groupedRow_le

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
