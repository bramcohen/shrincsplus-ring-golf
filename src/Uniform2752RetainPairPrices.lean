import Uniform2752RetainCommonFee
import Uniform2752RetainFeeTickets
import Uniform2752RetainThermalGrid

/-! The common pair row with replaceable cell prices. `Prices` carries one price for the coarse
nonempty rear, one for the coarse empty rear and one for each fine (mask, mask) cell; `Valid`
says each one dominates its contracted value. Then `commonPairRow t ≤ commonPairRowP P t`.
`intPrices` is the valid choice with the ticket-integer fees of `Uniform2752RetainFeeTickets`
and the terminal price on the t-grid of `Uniform2752RetainThermalGrid`; no field uses a classical
ceiling. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

structure Prices where
  /-- coarse nonempty rear, at (q K j b c p l) -/
  plus : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  /-- coarse empty rear, at (q K j b c p l) -/
  empty : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  /-- fine cell, at (q d m v K j b c p l) -/
  fine : ℕ → Fin 4 → Mask → Mask → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ

def Prices.Valid (P : Prices) : Prop :=
  (∀ q K j b c p l, j+b ≤ q → plusC q K j b c p l ≤ P.plus q K j b c p l) ∧
  (∀ q K j b c p l, emptyC q K j b c p l ≤ P.empty q K j b c p l) ∧
  (∀ q (d : Fin 4) m v K j b c p l, m ∈ first d → j+b ≤ q →
    response q d m v K j b c p l ≤ P.fine q d m v K j b c p l)

def pairRearP (P : Prices) (q : ℕ) (d : Fin 4) (m : Mask) (K j b c p l : ℕ)
    (D : Mask → ℚ) : ℚ :=
  if 5 ≤ K ∨ 6 ≤ j+b then
    D ∅ * P.empty q K j b c p l + (∑ v ∈ univ.erase (∅ : Mask), D v) * P.plus q K j b c p l
  else splitRear D (fun v => P.fine q d m v K j b c p l)

theorem pairRearC_le_P {P : Prices} (hP : P.Valid) (q : ℕ) {d : Fin 4} {m : Mask}
    (hm : m ∈ first d) (K j b c p l : ℕ) (D : Mask → ℚ) (nn : ∀ v, 0 ≤ D v) (hh : j+b ≤ q) :
    pairRearC q d m K j b c p l D ≤ pairRearP P q d m K j b c p l D := by
  unfold pairRearC pairRearP
  split_ifs
  · exact add_le_add (mul_le_mul_of_nonneg_left (hP.2.1 ..) (nn _))
      (mul_le_mul_of_nonneg_left (hP.1 q K j b c p l hh) (sum_nonneg fun v _ => nn v))
  · unfold splitRear
    exact add_le_add (mul_le_mul_of_nonneg_left (hP.2.2 q d m _ K j b c p l hm hh) (nn _))
      (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hP.2.2 q d m v K j b c p l hm hh) (nn _))

def pairBillP (P : Prices) (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : ℚ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1),
      peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      ∑ c ∈ range (j+b+1), pairRearP P q d m (k+n) j b c p l (fun v => peak (fun t => D v j b t c) b)
  else 0

theorem pairBillC_le_P {P : Prices} (hP : P.Valid) (q : ℕ) {d : Fin 4} {m : Mask}
    (hm : m ∈ first d) (A : PairCharges) (D : EndCharges) (k n b p l : ℕ) (hb : k+n+b ≤ q) :
    pairBillC q d m A D k n b p l ≤ pairBillP P q d m A D k n b p l := by
  unfold pairBillC pairBillP
  split_ifs
  · refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (peak_nn ..)
    have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact sum_le_sum fun c _ => pairRearC_le_P hP q hm _ j b c p l _ (fun _ => peak_nn ..)
      (by omega)
  · exact le_rfl

def pairGroupedP (P : Prices) (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    (picks N (s.base.two+s.base.three) (s.two+s.three) r : ℚ) *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (i+1), (picks i i s.one a : ℚ) *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) *
      pairBillP P q d m A D k n b (r-n+a-b) (i-a) / 2048^(r-n+a-b)

theorem pairGroupedC_le_P {P : Prices} (hP : P.Valid) (q : ℕ) (d : Fin 4) (A : PairCharges)
    (D : EndCharges) (s : Marked) (hs : s.base.lit + s.base.one ≤ q) :
    pairGroupedC q d A D s ≤ pairGroupedP P q d A D s := by
  dsimp only [pairGroupedC, pairGroupedP]
  refine sum_le_sum fun m hm => sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _)
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun b hb => ?_
  have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hn' := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have ha' := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hb' := Nat.lt_succ_iff.mp (mem_range.mp hb)
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (pairBillC_le_P hP q hm A D _ _ _ _ _ (by omega))
    (by positivity)

def commonPairRowP (P : Prices) (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          let D := finalLane HistU16B8N1.catalogue (2^500)
          commonPrefix k q A (pairGroupedP P q d A D) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

theorem commonPairRowC_le_P {P : Prices} (hP : P.Valid) (t : Fin 28) (lo : 3 ≤ t.val+1) :
    commonPairRowC t ≤ commonPairRowP P t := by
  unfold commonPairRowC commonPairRowP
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
  simp only [if_neg e]
  exact commonPrefix_mono (ledger allRanks HistU16B8N1.checked (by positivity : 0 < 2^500)
    (Event.width k) (t.val+1) (by omega))
    (fun s hs => pairGroupedC_le_P hP (t.val+1) d _ _ s (by
      have h := hs.1
      simp only [Counts.size] at h
      omega)) 7
    (s := ⟨⟨i,0,0,0⟩,0,0,0⟩)
    (by simp [Sound, Counts.size, Nat.lt_succ_iff.mp (mem_range.mp hi)])

theorem commonPairRow_le_P {P : Prices} (hP : P.Valid) (t : Fin 28) (lo : 3 ≤ t.val+1) :
    commonPairRow t ≤ commonPairRowP P t :=
  (commonPairRow_le t lo).trans (commonPairRowC_le_P hP t lo)

/-! ### The ticket-integer prices on the t-grid -/

theorem thermalGrid_nonneg (q K j b c p l s y : ℕ) : 0 ≤ thermalGrid q K j b c p l s y :=
  (thermal_nonneg ..).trans (thermal_le_grid ..)

def intPrices : Prices where
  plus q K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * feeInt q K s p y * thermalGrid q K j b c p l s y
  empty q K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * feeUnitInt q K s p y * thermalGrid q K j b c p l s y
  fine q d m v K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * feeFineInt q d m v K (j+b) s p y * thermalGrid q K j b c p l s y

theorem intPrices_valid : intPrices.Valid := by
  refine ⟨fun q K j b c p l _ => ?_, fun q K j b c p l => ?_,
    fun q d m v K j b c p l _ _ => ?_⟩
  · unfold plusC
    refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (feePlus_le_int ..) (Nat.cast_nonneg _))
      (thermal_le_grid ..) (thermal_nonneg ..)
      (mul_nonneg (Nat.cast_nonneg _) (feeInt_nonneg ..))
  · unfold emptyC
    refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (feeUnit_le_int ..) (Nat.cast_nonneg _))
      (thermal_le_grid ..) (thermal_nonneg ..)
      (mul_nonneg (Nat.cast_nonneg _) (feeUnitInt_nonneg ..))
  · rw [response_fee]
    refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (fee_le_fineInt ..) (Nat.cast_nonneg _))
      (thermal_le_grid ..) (thermal_nonneg ..)
      (mul_nonneg (Nat.cast_nonneg _) (feeFineInt_nonneg ..))

theorem commonPairRow_le_int (t : Fin 28) (lo : 3 ≤ t.val+1) :
    commonPairRow t ≤ commonPairRowP intPrices t :=
  commonPairRow_le_P intPrices_valid t lo

#print axioms commonPairRow_le_P
#print axioms commonPairRow_le_int

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
