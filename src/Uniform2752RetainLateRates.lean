import Uniform2752RetainPair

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

def commonRate (k : Fin 3) (b : Fin 11) : ℚ :=
  if b.val ≤ 2 then current (Event.width k) b
  else if b = 3 then 31/30 else if b = 4 then 481/480 else 1

theorem current_le_commonRate (k : Fin 3) (b : Fin 11) :
    current (Event.width k) b ≤ commonRate k b := by
  fin_cases k <;> fin_cases b <;> decide +kernel

def bounds (x y : ℚ) := 0 ≤ y ∧ x ≤ y

theorem bounds_add {a b c d : ℚ} (h : bounds a b) (g : bounds c d) :
    bounds (a+c) (b+d) :=
  ⟨add_nonneg h.1 g.1, add_le_add h.2 g.2⟩

theorem bounds_mul {a b x y : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (h : bounds x y) :
    bounds (a*x) (b*y) :=
  ⟨mul_nonneg (ha.trans hab) h.1,
    (mul_le_mul_of_nonneg_left h.2 ha).trans (mul_le_mul_of_nonneg_right hab h.1)⟩

theorem bounds_sum {ι : Type} {s : Finset ι} {f g : ι → ℚ}
    (h : ∀ i ∈ s, bounds (f i) (g i)) :
    bounds (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨sum_nonneg fun i hi => (h i hi).1, sum_le_sum fun i hi => (h i hi).2⟩

theorem planned_rate {s : Marked} {q : ℕ} {r R : ℚ} (hr : 0 ≤ r) (inc : r ≤ R)
    (hs : Sound s q) {f g : ℕ → ℕ → ℕ → ℚ}
    (h : ∀ n t c, Reach s q n t c → bounds (f n t c) (g n t c)) :
    bounds (Cohorts.planned s (q-s.base.size) r f)
      (Cohorts.planned s (q-s.base.size) R g) := by
  unfold Cohorts.planned dualScan scan
  iterate 4
    refine bounds_sum fun i hi => ?_
    refine bounds_mul (by unfold Cohorts.unit; positivity) le_rfl ?_
  refine bounds_sum fun e he => ?_
  refine bounds_mul (by unfold Cohorts.unit; positivity) ?_ ?_
  · unfold Cohorts.unit
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr inc _) (Nat.cast_nonneg _)
  apply h
  simp only [mem_range, Sound, Reach, Counts.size] at *
  omega

def commonPrefix (k : Fin 3) (q : ℕ) (A : PairCharges) (V : Marked → ℚ) :
    ℕ → Marked → ℚ
  | 0, s => V s
  | p+1, s =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    ChainRim.pairedStep s q 26 (commonRate k b) (A b ∅ s.base.lit)
      fun j n t c z => commonPrefix k q A V p (s.step j n t c z)

theorem commonPrefix_bound {k : Fin 3} {q : ℕ} {A : PairCharges} {D : EndCharges}
    {V W : Marked → ℚ} (ac : Accounts (Event.width k) q A D)
    (h : ∀ s, Sound s q → bounds (V s) (W s)) (p : ℕ) {s : Marked} (hs : Sound s q) :
    bounds (prefixPrice (Event.width k) q A V p s) (commonPrefix k q A W p s) := by
  induction p generalizing s with
  | zero => exact h s hs
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    rw [prefixPrice, commonPrefix]
    unfold ChainRim.pairedStep
    apply planned_rate (currentPos ..) (current_le_commonRate k b) hs
    intro n t c r
    split
    · apply bounds_sum
      intro j hj
      have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have nn (z) : 0 ≤ A b ∅ s.base.lit n t j z :=
        (le_max_left ..).trans (ac.safe b (by unfold b; simp; omega) ∅ _ _ _
          r.1 r.fit.2.1 _ jle z)
      apply bounds_add
      · exact bounds_mul (nn false) le_rfl (ih (hs.advance r jle (by decide) (fun _ => rfl)))
      by_cases eq : j = s.base.lit+n
      · subst j
        simp only [ac.stop, zero_mul, bounds, le_refl, and_self]
      exact bounds_mul (nn true) le_rfl (ih (hs.advance r jle le_rfl (fun e => (eq e).elim)))
    exact ⟨le_rfl,le_rfl⟩

theorem pairGrouped_nn (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) : 0 ≤ pairGrouped q d A D s := by
  refine le_trans ?_ (pairGrouped_bound q d A D s)
  dsimp only [splitGrouped]
  apply sum_nonneg
  intro m _
  iterate 3
    apply sum_nonneg
    intro _ _
    apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro _ _
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by positivity)
  unfold splitBill
  split
  · apply sum_nonneg
    intro j _
    apply mul_nonneg (peak_nn ..)
    apply sum_nonneg
    intro c _
    rw [splitRear_eq]
    exact sum_nonneg fun v _ => mul_nonneg (peak_nn ..) (le_max_left ..)
  exact le_rfl

def commonPairRow (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          let D := finalLane HistU16B8N1.catalogue (2^500)
          commonPrefix k q A (pairGrouped q d A D) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

theorem groupedPair_le_common (t : Fin 28) : groupedPairRow t ≤ commonPairRow t := by
  unfold groupedPairRow commonPairRow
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
  let A := lanes shelf (2^500) (Event.width k)
  let D := finalLane HistU16B8N1.catalogue (2^500)
  have initial : Sound (⟨⟨i,0,0,0⟩,0,0,0⟩ : Marked) (t.val+1) := by
    simp [Sound, Counts.size, Nat.lt_succ_iff.mp (mem_range.mp hi)]
  exact (commonPrefix_bound (k:=k) (V:=pairGrouped (t.val+1) d A D)
    (W:=pairGrouped (t.val+1) d A D)
    (ledger allRanks HistU16B8N1.checked (by positivity : 0 < 2^500)
      (Event.width k) (t.val+1) (by omega))
    (fun s _ => ⟨pairGrouped_nn .., le_rfl⟩) 7 initial).2

theorem zRow_le_commonPairRow (t : Fin 28) (lo : 3 ≤ t.val+1) :
    zRow t ≤ commonPairRow t :=
  (zRow_le_groupedPairRow t lo).trans (groupedPair_le_common t)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
