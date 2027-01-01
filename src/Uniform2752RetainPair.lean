import Uniform2752RetainSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Tight.Bulk.Joint2752 (zRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 65536

def rearEntry (q K j b c p l : ℕ) (empty : Bool) (a : Fin 4 × Mask × Mask) : ℚ :=
  if a.2.1 ∈ first a.1 ∧ decide (a.2.2 = ∅) = empty then
    response q a.1 a.2.1 a.2.2 K j b c p l
  else 0

def rearPeak (q K j b c p l : ℕ) (empty : Bool) : ℚ :=
  univ.sup' univ_nonempty (rearEntry q K j b c p l empty)

theorem le_rearPeak (q K j b c p l : ℕ) {d : Fin 4} {m : Mask} (hm : m ∈ first d)
    (v : Mask) (empty : Bool) (hv : decide (v = ∅) = empty) :
    response q d m v K j b c p l ≤ rearPeak q K j b c p l empty := by
  have hh := le_sup' (rearEntry q K j b c p l empty) (mem_univ (d,m,v))
  exact le_trans (le_of_eq (by simp only [rearEntry, if_pos (And.intro hm hv)])) hh

theorem rearPeak_le (q K j b c p l : ℕ) (empty : Bool) (U : ℚ) (nn : 0 ≤ U)
    (h : ∀ d m, m ∈ first d → ∀ v, decide (v = ∅) = empty →
      response q d m v K j b c p l ≤ U) :
    rearPeak q K j b c p l empty ≤ U := by
  apply sup'_le
  intro a _
  unfold rearEntry
  split
  · rename_i ha
    exact h _ _ ha.1 _ ha.2
  exact nn

def pairRear (q : ℕ) (d : Fin 4) (m : Mask) (K j b c p l : ℕ) (D : Mask → ℚ) : ℚ :=
  if 5 ≤ K ∨ 6 ≤ j+b then
    D ∅ * rearPeak q K j b c p l true +
      (∑ v ∈ univ.erase (∅ : Mask), D v) * rearPeak q K j b c p l false
  else splitRear D (fun v => response q d m v K j b c p l)

theorem pairRear_bound (q : ℕ) {d : Fin 4} {m : Mask} (hm : m ∈ first d)
    (K j b c p l : ℕ) (D : Mask → ℚ) (nn : ∀ v, 0 ≤ D v) :
    splitRear D (fun v => response q d m v K j b c p l) ≤ pairRear q d m K j b c p l D := by
  unfold pairRear
  split
  · refine (splitRear_le D _ (rearPeak q K j b c p l false) nn ?_).trans ?_
    · intro v hv
      exact le_rearPeak _ _ _ _ _ _ _ hm v false (by simp [hv])
    exact add_le_add (mul_le_mul_of_nonneg_left
      (le_rearPeak _ _ _ _ _ _ _ hm ∅ true (by simp)) (nn _)) le_rfl
  exact le_rfl

def pairBill (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : ℚ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1),
      peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      ∑ c ∈ range (j+b+1), pairRear q d m (k+n) j b c p l (fun v => peak (fun t => D v j b t c) b)
  else 0

theorem pairBill_bound (q : ℕ) {d : Fin 4} {m : Mask} (hm : m ∈ first d)
    (A : PairCharges) (D : EndCharges) (k n b p l : ℕ) :
    splitBill q d m A D k n b p l ≤ pairBill q d m A D k n b p l := by
  unfold splitBill pairBill
  split
  · apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (peak_nn ..)
    exact sum_le_sum fun c _ => pairRear_bound q hm (k+n) j b c p l _ (fun _ => peak_nn ..)
  exact le_rfl

def pairGrouped (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) (s : Marked) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    (picks N (s.base.two+s.base.three) (s.two+s.three) r : ℚ) *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (i+1), (picks i i s.one a : ℚ) *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) *
      pairBill q d m A D k n b (r-n+a-b) (i-a) / 2048^(r-n+a-b)

theorem pairGrouped_bound (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) : splitGrouped q d A D s ≤ pairGrouped q d A D s := by
  dsimp only [splitGrouped, pairGrouped]
  apply sum_le_sum
  intro m hm
  iterate 3
    apply sum_le_sum
    intro _ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro _ _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pairBill_bound q hm A D _ _ _ _ _) (by positivity))
    (by positivity)

theorem prefix_order {u q : ℕ} {A : PairCharges} {D : EndCharges}
    {V W : Marked → ℚ} (ac : Accounts u q A D) (h : ∀ s, V s ≤ W s)
    (p : ℕ) {s : Marked} (hs : Sound s q) :
    prefixPrice u q A V p s ≤ prefixPrice u q A W p s := by
  induction p generalizing s with
  | zero => exact h s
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
        exact mul_le_mul_of_nonneg_left (ih (hs.advance r jle le_rfl (fun e => (eq e).elim))) (nn true)
    exact le_rfl

def groupedPairRow (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          let D := finalLane HistU16B8N1.catalogue (2^500)
          widthPrefix k q A (pairGrouped q d A D) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

theorem refined_le_pair (t : Fin 28) : refinedGroupedRow t ≤ groupedPairRow t := by
  unfold refinedGroupedRow groupedPairRow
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
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases e : i = 0
  · simp only [e, if_true, le_refl]
  simp only [if_neg e, widthPrefix_eq]
  exact prefix_order (ledger allRanks HistU16B8N1.checked (by positivity : 0 < 2^500)
    (Event.width k) (t.val+1) (by omega)) (pairGrouped_bound _ _ _ _) 7
      (by simp [Sound, Counts.size, Nat.lt_succ_iff.mp (mem_range.mp hi)])

theorem zRow_le_groupedPairRow (t : Fin 28) (lo : 3 ≤ t.val+1) :
    zRow t ≤ groupedPairRow t :=
  (zRow_le_refinedGroupedRow t lo).trans (refined_le_pair t)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
