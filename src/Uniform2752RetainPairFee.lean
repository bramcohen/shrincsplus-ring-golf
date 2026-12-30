import Uniform2752RetainPair
import Uniform2752RetainContract

/-! Uniform2754WorkerThreeGroupedPair2752 §§3,5: the coefficientwise fee comparison for the
selected grouped route. In the coarse region (K ≥ 5 or h ≥ 6) the two rear peaks of
`pairRear` are bounded by fee contractions built from the source rows:
* nonempty rears: front coefficient maximum over all first masks at K (each mask lies in exactly
  one `first d`) times the rear coefficient maximum over nonempty masks and all count keys at q;
* the empty rear: the same front maximum times the unit rear (one front coefficient at s = 0).
Regions (and so the two high flags) stay separate and every product keeps its own degree.
`groupedPairRowC` is `groupedPairRow` with these contractions; `groupedPairRow_le` compares them.
-/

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
set_option maxRecDepth 16000
set_option exponentiation.threshold 65536

/-- Front coefficient maximum over every first mask (all d) at count K. -/
def frontAll (q K : ℕ) (reg : Region) (r i : ℕ) : ℚ :=
  (univ : Finset (Fin 4 × Mask)).fold max 0 fun x =>
    if x.2 ∈ first x.1 then (sharedRaw.expand.P q x.1 K x.2 reg r).coeff i else 0

/-- Rear coefficient maximum over nonempty masks and every count key at load q. -/
def rearPlus (q : ℕ) (reg : Region) (s r i : ℕ) : ℚ :=
  ((univ.erase (∅ : Mask)) ×ˢ range (q+1)).fold max 0
    fun x => (sharedRaw.expand.T q 0 (limitOf q x.2) x.1 reg s r).coeff i

/-- The empty rear coefficient; its class does not depend on the count key. -/
def rearEmpty (q : ℕ) (reg : Region) (s r i : ℕ) : ℚ :=
  (sharedRaw.expand.T q 0 0 ∅ reg s r).coeff i

def feePlus (q K s p y : ℕ) : ℚ :=
  (p.factorial : ℚ) * ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
    ∑ x ∈ antidiagonal ((q+1)*p+y), frontAll q K reg r x.1 * rearPlus q reg s r x.2

def feeEmpty (q K s p y : ℕ) : ℚ :=
  (p.factorial : ℚ) * ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
    ∑ x ∈ antidiagonal ((q+1)*p+y), frontAll q K reg r x.1 * rearEmpty q reg s r x.2

theorem frontAll_ge (q : ℕ) {d : Fin 4} {m : Mask} (hm : m ∈ first d) (K : ℕ) (reg : Region)
    (r i : ℕ) : (sharedRaw.expand.P q d K m reg r).coeff i ≤ frontAll q K reg r i :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨(d, m), mem_univ _, by simp only [if_pos hm, le_refl]⟩)

theorem frontAll_nonneg (q K : ℕ) (reg : Region) (r i : ℕ) : 0 ≤ frontAll q K reg r i :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

theorem rearPlus_nonneg (q : ℕ) (reg : Region) (s r i : ℕ) : 0 ≤ rearPlus q reg s r i :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

theorem rearEmpty_nonneg (q : ℕ) (reg : Region) (s r i : ℕ) : 0 ≤ rearEmpty q reg s r i :=
  sharedT_nonneg ..

theorem rearPlus_ge (q : ℕ) (d : Fin 4) {v : Mask} (hv : v ≠ ∅) {h : ℕ} (hh : h ≤ q)
    (reg : Region) (s r i : ℕ) :
    (sharedRaw.expand.T q d (limitOf q h) v reg s r).coeff i ≤ rearPlus q reg s r i :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨(v, h), mem_product.mpr ⟨mem_erase.mpr ⟨hv, mem_univ _⟩,
    mem_range.mpr (Nat.lt_succ_of_le hh)⟩, le_rfl⟩)

theorem empty_not_isolated : ¬ isolated (∅ : Mask) := by
  rintro ⟨i, -, h⟩
  exact (Finset.singleton_ne_empty i) h.symm

theorem rear_empty_eq (q : ℕ) (d : Fin 4) (n : ℕ) (reg : Region) (s r : ℕ) :
    sharedRaw.expand.T q d n ∅ reg s r = sharedRaw.expand.T q 0 0 ∅ reg s r := by
  change rightFeature reg q s r (sharedRaw.G q (lateClass ∅ n) ∅ reg.high s) =
    rightFeature reg q s r (sharedRaw.G q (lateClass ∅ 0) ∅ reg.high s)
  simp only [lateClass, if_neg empty_not_isolated]

theorem fee_le_feePlus (q : ℕ) {d : Fin 4} {m : Mask} (hm : m ∈ first d) {v : Mask}
    (hv : v ≠ ∅) (K h s p y : ℕ) (hh : h ≤ q) : fee q d m v K h s p y ≤ feePlus q K s p y := by
  unfold fee feePlus
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun reg _ => sum_le_sum fun r _ => ?_)
    (Nat.cast_nonneg _)
  rw [coeff_mul]
  exact sum_le_sum fun x _ => mul_le_mul (frontAll_ge q hm K reg r _)
    (rearPlus_ge q d hv hh reg s r _) (sharedT_nonneg ..) (frontAll_nonneg ..)

theorem fee_le_feeEmpty (q : ℕ) {d : Fin 4} {m : Mask} (hm : m ∈ first d)
    (K h s p y : ℕ) : fee q d m ∅ K h s p y ≤ feeEmpty q K s p y := by
  unfold fee feeEmpty
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun reg _ => sum_le_sum fun r _ => ?_)
    (Nat.cast_nonneg _)
  rw [coeff_mul, rear_empty_eq]
  exact sum_le_sum fun x _ => mul_le_mul (frontAll_ge q hm K reg r _) le_rfl
    (sharedT_nonneg ..) (frontAll_nonneg ..)

theorem feePlus_nonneg (q K s p y : ℕ) : 0 ≤ feePlus q K s p y := by
  unfold feePlus
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (frontAll_nonneg ..) (rearPlus_nonneg ..))

theorem feeEmpty_nonneg (q K s p y : ℕ) : 0 ≤ feeEmpty q K s p y := by
  unfold feeEmpty
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (frontAll_nonneg ..) (rearEmpty_nonneg ..))


/-! ### The empty rear is at most the unit (doc §3 item 1, §5.3) -/

theorem finalRows_empty (q h : ℕ) (big : Bool) : finalRows q h ∅ big = oneTicket := by
  unfold finalRows
  simp [Wide.History2754.firstLoss, MenuDP.menuSlots, iLayer]

theorem backRow_empty_le (q n : ℕ) (big : Bool) (s e j : ℕ) :
    backRow q n ∅ big s e j ≤ oneTicket e s j := by
  unfold backRow
  split_ifs
  · unfold ceilingOn
    apply Finset.sup_le
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hk := hx.2.2
    have hv : x.2 = ∅ := by
      simp only [lastKey, if_neg empty_not_isolated, Finset.card_empty] at hk
      split_ifs at hk with h1 h2
      · simp at hk
      · simp at hk
      · exact Finset.card_eq_zero.mp (Prod.mk.inj hk).2
    simp only [hv, finalRows_empty, le_refl]
  · rw [finalRows_empty]

/-- The unit rear on the step-two rows: only (e,s,j) = (0,0,0). -/
def unitG (e s j : ℕ) : ℚ := if e = 0 ∧ s = 0 ∧ j = 0 then 1 else 0

theorem sharedG_empty_le (q : ℕ) (big : Bool) (s e j : ℕ) :
    sharedRaw.G q 0 ∅ big s e j ≤ unitG e s j := by
  change (backRow q 0 ∅ big s e j : ℚ) / MenuDP.factor e s ≤ unitG e s j
  have hb := backRow_empty_le q 0 big s e j
  unfold oneTicket at hb
  unfold unitG
  split_ifs at hb ⊢ with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    have f1 : MenuDP.factor 0 0 = 1 := by simp [MenuDP.factor]
    rw [f1, div_one]
    exact_mod_cast hb
  · have : backRow q 0 ∅ big s e j = 0 := Nat.le_zero.mp hb
    rw [this]
    simp

/-- The unit rear coefficient. -/
def unitRear (reg : Region) (s r i : ℕ) : ℚ :=
  if s = 0 ∧ r = 0 ∧ i = 0 ∧ reg.right 0 then 1 else 0

theorem rearEmpty_le_unit (q : ℕ) (reg : Region) (s r i : ℕ) :
    rearEmpty q reg s r i ≤ unitRear reg s r i := by
  unfold rearEmpty
  change (rightFeature reg q s r (sharedRaw.G q (lateClass ∅ 0) ∅ reg.high s)).coeff i ≤ _
  simp only [lateClass, if_neg empty_not_isolated]
  unfold rightFeature feature
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  have bound : ∀ e ∈ range (q+1), ∀ j ∈ range (e+1),
      (if i = (q+1)*(e-s-r)+j then sharedRaw.G q 0 ∅ reg.high s e j * (rightWeight reg s r e j : ℚ)
        else 0) ≤
      if i = (q+1)*(e-s-r)+j then unitG e s j * (rightWeight reg s r e j : ℚ) else 0 := by
    intro e _ j _
    split_ifs
    · exact mul_le_mul_of_nonneg_right (sharedG_empty_le ..) (Nat.cast_nonneg _)
    · exact le_rfl
  refine (sum_le_sum fun e he => sum_le_sum fun j hj => bound e he j hj).trans (le_of_eq ?_)
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos q)) (fun e _ he =>
    sum_eq_zero fun j _ => by simp [unitG, he])]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr Nat.zero_lt_one) (fun j _ hj =>
    by simp [unitG, hj])]
  unfold unitG unitRear rightWeight
  by_cases hs : s = 0 <;> by_cases hr : r = 0 <;> by_cases hi : i = 0 <;>
    simp [hs, hr, hi]

/-- The empty fee: one front coefficient, only at s = 0 (doc §1, F₀). -/
def feeUnit (q K s p y : ℕ) : ℚ :=
  if s = 0 then (p.factorial : ℚ) *
    ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset,
      (if reg.right 0 then frontAll q K reg 0 ((q+1)*p+y) else 0)
  else 0

theorem feeEmpty_le_unit (q K s p y : ℕ) : feeEmpty q K s p y ≤ feeUnit q K s p y := by
  have step : feeEmpty q K s p y ≤ (p.factorial : ℚ) *
      ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
        ∑ x ∈ antidiagonal ((q+1)*p+y), frontAll q K reg r x.1 * unitRear reg s r x.2 := by
    unfold feeEmpty
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun reg _ => sum_le_sum fun r _ =>
      sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (rearEmpty_le_unit ..) (frontAll_nonneg ..)
  refine step.trans (le_of_eq ?_)
  unfold feeUnit
  by_cases hs : s = 0
  · rw [if_pos hs]
    congr 1
    refine sum_congr rfl fun reg _ => ?_
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos q)) (fun r _ hr =>
      sum_eq_zero fun x _ => by simp [unitRear, hr])]
    rw [sum_eq_single_of_mem ((q+1)*p+y, 0) (mem_antidiagonal.mpr (Nat.add_zero _))
      (fun x hx hne => by
        have h2 : x.2 ≠ 0 := by
          intro h0
          apply hne
          have := mem_antidiagonal.mp hx
          ext <;> simp_all
        simp [unitRear, h2])]
    unfold unitRear
    by_cases hreg : reg.right 0 <;> simp [hs, hreg]
  · rw [if_neg hs]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun reg _ => sum_eq_zero fun r _ =>
      sum_eq_zero fun x _ => by simp [unitRear, hs])

theorem feeUnit_nonneg (q K s p y : ℕ) : 0 ≤ feeUnit q K s p y := by
  unfold feeUnit
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun reg _ => by
      split_ifs
      · exact frontAll_nonneg ..
      · exact le_rfl)
  · exact le_rfl

/-- Coarse contraction for the nonempty rears. -/
def plusC (q K j b c p l : ℕ) : ℚ :=
  ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * feePlus q K s p y * thermal q K j b c p l s y

/-- Coarse contraction for the empty rear, with the unit rear (only s = 0 contributes). -/
def emptyC (q K j b c p l : ℕ) : ℚ :=
  ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * feeUnit q K s p y * thermal q K j b c p l s y

theorem plusC_nonneg (q K j b c p l : ℕ) : 0 ≤ plusC q K j b c p l :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (feePlus_nonneg ..)) (thermal_nonneg ..)

theorem emptyC_nonneg (q K j b c p l : ℕ) : 0 ≤ emptyC q K j b c p l :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (feeUnit_nonneg ..)) (thermal_nonneg ..)

theorem rearPeak_le_plusC (q K j b c p l : ℕ) (hh : j+b ≤ q) :
    rearPeak q K j b c p l false ≤ plusC q K j b c p l := by
  refine rearPeak_le q K j b c p l false _ (plusC_nonneg ..) ?_
  intro d m hm v hv
  have hv' : v ≠ ∅ := by simpa using hv
  rw [response_fee]
  unfold plusC
  refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (thermal_nonneg ..)
  exact mul_le_mul_of_nonneg_left (fee_le_feePlus q hm hv' K _ s p y hh) (Nat.cast_nonneg _)

theorem rearPeak_le_emptyC (q K j b c p l : ℕ) :
    rearPeak q K j b c p l true ≤ emptyC q K j b c p l := by
  refine rearPeak_le q K j b c p l true _ (emptyC_nonneg ..) ?_
  intro d m hm v hv
  have hv' : v = ∅ := by simpa using hv
  subst hv'
  rw [response_fee]
  unfold emptyC
  refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (thermal_nonneg ..)
  exact mul_le_mul_of_nonneg_left ((fee_le_feeEmpty q hm K _ s p y).trans (feeEmpty_le_unit ..))
    (Nat.cast_nonneg _)

def pairRearC (q : ℕ) (d : Fin 4) (m : Mask) (K j b c p l : ℕ) (D : Mask → ℚ) : ℚ :=
  if 5 ≤ K ∨ 6 ≤ j+b then
    D ∅ * emptyC q K j b c p l +
      (∑ v ∈ univ.erase (∅ : Mask), D v) * plusC q K j b c p l
  else splitRear D (fun v => response q d m v K j b c p l)

theorem pairRear_le_C (q : ℕ) (d : Fin 4) (m : Mask) (K j b c p l : ℕ) (D : Mask → ℚ)
    (nn : ∀ v, 0 ≤ D v) (hh : j+b ≤ q) :
    pairRear q d m K j b c p l D ≤ pairRearC q d m K j b c p l D := by
  unfold pairRear pairRearC
  split_ifs
  · exact add_le_add (mul_le_mul_of_nonneg_left (rearPeak_le_emptyC ..) (nn _))
      (mul_le_mul_of_nonneg_left (rearPeak_le_plusC q K j b c p l hh)
        (sum_nonneg fun v _ => nn v))
  · exact le_rfl

def pairBillC (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : ℚ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1),
      peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      ∑ c ∈ range (j+b+1), pairRearC q d m (k+n) j b c p l (fun v => peak (fun t => D v j b t c) b)
  else 0

theorem pairBill_le_C (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) (hb : k+n+b ≤ q) :
    pairBill q d m A D k n b p l ≤ pairBillC q d m A D k n b p l := by
  unfold pairBill pairBillC
  split_ifs
  · refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (peak_nn ..)
    have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact sum_le_sum fun c _ => pairRear_le_C q d m _ j b c p l _ (fun _ => peak_nn ..)
      (by omega)
  · exact le_rfl

def pairGroupedC (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) (s : Marked) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    (picks N (s.base.two+s.base.three) (s.two+s.three) r : ℚ) *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (i+1), (picks i i s.one a : ℚ) *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) *
      pairBillC q d m A D k n b (r-n+a-b) (i-a) / 2048^(r-n+a-b)

theorem pairGrouped_le_C (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) (hs : s.base.lit + s.base.one ≤ q) :
    pairGrouped q d A D s ≤ pairGroupedC q d A D s := by
  dsimp only [pairGrouped, pairGroupedC]
  refine sum_le_sum fun m _ => sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_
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
  exact div_le_div_of_nonneg_right (pairBill_le_C q d m A D _ _ _ _ _ (by omega))
    (by positivity)

/-- `groupedPairRow` with the coarse fee contractions. -/
def groupedPairRowC (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          let D := finalLane HistU16B8N1.catalogue (2^500)
          widthPrefix k q A (pairGroupedC q d A D) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

theorem groupedPairRow_le (t : Fin 28) (lo : 3 ≤ t.val+1) :
    groupedPairRow t ≤ groupedPairRowC t := by
  unfold groupedPairRow groupedPairRowC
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
  exact prefix_mono (ledger allRanks HistU16B8N1.checked (by positivity : 0 < 2^500)
    (Event.width k) (t.val+1) (by omega))
    (fun s hs => pairGrouped_le_C (t.val+1) d _ _ s (by
      have h := hs.1
      simp only [Counts.size] at h
      omega)) 7
    (s := ⟨⟨i,0,0,0⟩,0,0,0⟩)
    (by simp [Sound, Counts.size, Nat.lt_succ_iff.mp (mem_range.mp hi)])

theorem zRow_le_groupedPairRowC (t : Fin 28) (lo : 3 ≤ t.val+1) :
    Tight.Bulk.Joint2752.zRow t ≤ groupedPairRowC t :=
  (zRow_le_groupedPairRow t lo).trans (groupedPairRow_le t lo)

#print axioms feeEmpty_le_unit
#print axioms groupedPairRow_le
#print axioms zRow_le_groupedPairRowC

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
