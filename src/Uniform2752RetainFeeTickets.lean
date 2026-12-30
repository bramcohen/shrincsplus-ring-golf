import Uniform2752RetainPairFee

/-! Uniform2754WorkerThreeGroupedPair2752 §3: the contracted fees in terms of the ticket
integers. `xMax` is the front ticket integer x(n,i), the maximum of `initialRows` over every
first mask; `zMax` is the rear ticket integer z(e,s,u), the maximum of `finalRows` over the
nonempty masks with their attainable count keys and over the pooled classes. Neither uses a
classical ceiling: each pooled class is contained in the family the maximum runs over. The
front and rear coefficient maxima are bounded by the feature coefficients with these integers
at denominators `MenuDP.factor n 0` = 2^(42n) and `MenuDP.factor e s` = 2^(42e+11s). -/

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

/-- Front ticket integer x(l,j) at count K: the maximum over all first masks. -/
def xMax (q K : ℕ) (big : Bool) (l j : ℕ) : ℕ :=
  ((univ : Finset (Fin 4 × Mask)).filter fun x => x.2 ∈ first x.1).sup
    fun x => initialRows q x.1 K x.2 big l 0 j

theorem frontRow_le_xMax (q : ℕ) {d : Fin 4} {m : Mask} (hm : m ∈ first d) (K : ℕ) (big : Bool)
    (l j : ℕ) : frontRow q d K m big l j ≤ xMax q K big l j := by
  unfold frontRow
  split_ifs
  · unfold ceilingOn
    apply Finset.sup_le
    intro x hx
    simp only [Finset.mem_filter] at hx
    exact Finset.le_sup (f := fun x : Fin 4 × Mask => initialRows q x.1 K x.2 big l 0 j)
      (mem_filter.mpr ⟨mem_univ _, hx.2.1⟩)
  · exact Finset.le_sup (f := fun x : Fin 4 × Mask => initialRows q x.1 K x.2 big l 0 j)
      (mem_filter.mpr ⟨mem_univ _, hm⟩)

/-- Rear ticket integer z(e,s,j): the maximum over nonempty masks, their keys at load q and the
members of their pooled classes. -/
def zMax (q : ℕ) (big : Bool) (s e j : ℕ) : ℕ :=
  max (((univ : Finset (Fin 12 × Mask)).filter fun x => MenuDP.allowed q (x.1.val, x.2) ∧ x.2 ≠ ∅ ∧
        (x.1.val ≤ 5 ∨ 10 ≤ x.1.val)).sup
        fun x => finalRows q x.1.val x.2 big e s j)
    (((univ.erase (∅ : Mask)) ×ˢ range (q+1)).sup
        fun x => finalRows q (lateClass x.1 (limitOf q x.2)) x.1 big e s j)

theorem key_ne_empty {v : Mask} (hv : v ≠ ∅) (n : ℕ) (x : ℕ × Mask)
    (hk : lastKey x = lastKey (n, v)) : x.2 ≠ ∅ := by
  intro hx
  have h0 : lastKey x = (0, 0) := by
    simp only [lastKey, hx, if_neg empty_not_isolated, Finset.card_empty]
  rw [h0] at hk
  simp only [lastKey] at hk
  by_cases hi : isolated v
  · simp only [hi, if_true] at hk
    split_ifs at hk <;> simp [Prod.ext_iff] at hk
  · simp only [hi, if_false, Prod.mk.injEq, true_and] at hk
    exact hv (Finset.card_eq_zero.mp hk.symm)

/-- Only the pooled case needs reachability. For smaller loads the unpooled
branch may use an intermediate count because the block limit is capped at q. -/
private theorem pooled_key_reachable {q h : ℕ} (lo : 13 ≤ q) (v : Mask)
    (x : ℕ × Mask) (ha : MenuDP.allowed q x)
    (hk : lastKey x = lastKey (lateClass v (limitOf q h) % 12, v)) :
    x.1 ≤ 5 ∨ 10 ≤ x.1 := by
  have hr : limitOf q h ≤ 5 ∨ 10 ≤ limitOf q h := by
    unfold limitOf Wide.History2754.Draws.blockLimit
    split_ifs <;> omega
  have ht : (lastKey (lateClass v (limitOf q h) % 12, v)).1 ≤ 1 := by
    by_cases hv : isolated v
    · have hn : min 11 (limitOf q h) % 12 ≤ 5 ∨ min 11 (limitOf q h) % 12 = 10 ∨
          min 11 (limitOf q h) % 12 = 11 := by
        rw [Nat.mod_eq_of_lt (by omega : min 11 (limitOf q h) < 12)]
        omega
      simp only [lastKey, lateClass, if_pos hv, if_pos hn, le_refl]
    · simp [lastKey, hv]
  rw [← hk] at ht
  by_cases hi : isolated x.2
  · simp only [lastKey, if_pos hi] at ht
    split_ifs at ht <;> simp only at ht <;> omega
  · exact Or.inl (by rw [ha.2 hi]; omega)

theorem backRow_le_zMax (q : ℕ) {v : Mask} (hv : v ≠ ∅) {h : ℕ} (hh : h ≤ q) (big : Bool)
    (s e j : ℕ) :
    backRow q (lateClass v (limitOf q h)) v big s e j ≤ zMax q big s e j := by
  unfold backRow zMax
  split_ifs with hp
  · refine le_max_of_le_left ?_
    unfold ceilingOn
    apply Finset.sup_le
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hx' := hx.2
    exact Finset.le_sup (f := fun x : Fin 12 × Mask => finalRows q x.1.val x.2 big e s j)
      (mem_filter.mpr ⟨mem_univ _, hx'.1, key_ne_empty hv _ (x.1.val, x.2) hx'.2,
        pooled_key_reachable (h := h) hp.1 v (x.1.val, x.2) hx'.1 hx'.2⟩)
  · refine le_max_of_le_right ?_
    exact Finset.le_sup (f := fun x : Mask × ℕ => finalRows q (lateClass x.1 (limitOf q x.2)) x.1 big e s j)
      (b := (v, h)) (mem_product.mpr ⟨mem_erase.mpr ⟨hv, mem_univ _⟩, mem_range.mpr (by omega)⟩)

/-- Front coefficient with the ticket integer. -/
def frontInt (q K : ℕ) (reg : Region) (r i : ℕ) : ℚ :=
  ∑ a ∈ range (q+1), ∑ e ∈ range (a+1),
    if i = (q+1)*a+(e-r) then (xMax q K reg.high a e : ℚ) / MenuDP.factor a 0 * leftWeight reg r a e
    else 0

/-- Rear coefficient with the ticket integer. -/
def rearInt (q : ℕ) (reg : Region) (s r i : ℕ) : ℚ :=
  ∑ e ∈ range (q+1), ∑ j ∈ range (e+1),
    if i = (q+1)*(e-s-r)+j then (zMax q reg.high s e j : ℚ) / MenuDP.factor e s * rightWeight reg s r e j
    else 0

theorem frontInt_nonneg (q K : ℕ) (reg : Region) (r i : ℕ) : 0 ≤ frontInt q K reg r i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (factorOk _ _).le) (Nat.cast_nonneg _)
    · exact le_rfl

theorem rearInt_nonneg (q : ℕ) (reg : Region) (s r i : ℕ) : 0 ≤ rearInt q reg s r i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (factorOk _ _).le) (Nat.cast_nonneg _)
    · exact le_rfl

theorem frontAll_le_int (q K : ℕ) (reg : Region) (r i : ℕ) :
    frontAll q K reg r i ≤ frontInt q K reg r i := by
  unfold frontAll
  apply (Finset.fold_max_le _).mpr
  refine ⟨frontInt_nonneg q K reg r i, ?_⟩
  intro x _
  split_ifs with hm
  · change (leftFeature reg q r (sharedRaw.F q x.1 K x.2 reg.high)).coeff i ≤ _
    unfold leftFeature feature frontInt
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    refine sum_le_sum fun a _ => sum_le_sum fun e _ => ?_
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine div_le_div_of_nonneg_right ?_ (factorOk _ _).le
      exact_mod_cast frontRow_le_xMax q hm K reg.high a e
    · exact le_rfl
  · exact frontInt_nonneg ..

theorem rearPlus_le_int (q : ℕ) (reg : Region) (s r i : ℕ) :
    rearPlus q reg s r i ≤ rearInt q reg s r i := by
  unfold rearPlus
  apply (Finset.fold_max_le _).mpr
  refine ⟨rearInt_nonneg q reg s r i, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := mem_product.mp hx
  have hv : x.1 ≠ ∅ := (mem_erase.mp h1).1
  have hh : x.2 ≤ q := Nat.lt_succ_iff.mp (mem_range.mp h2)
  change (rightFeature reg q s r (sharedRaw.G q (lateClass x.1 (limitOf q x.2)) x.1 reg.high s)).coeff i ≤ _
  unfold rightFeature feature rearInt
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  refine sum_le_sum fun e _ => sum_le_sum fun j _ => ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    change (backRow q (lateClass x.1 (limitOf q x.2)) x.1 reg.high s e j : ℚ) / MenuDP.factor e s ≤ _
    refine div_le_div_of_nonneg_right ?_ (factorOk _ _).le
    exact_mod_cast backRow_le_zMax q hv hh reg.high s e j
  · exact le_rfl

/-- The nonempty fee with the ticket integers (doc §3, p! V(s,p,y) before the grid). -/
def feeInt (q K s p y : ℕ) : ℚ :=
  (p.factorial : ℚ) * ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
    ∑ x ∈ antidiagonal ((q+1)*p+y), frontInt q K reg r x.1 * rearInt q reg s r x.2

/-- The empty fee with the ticket integer (doc §3, p! x(p,y) before the grid). -/
def feeUnitInt (q K s p y : ℕ) : ℚ :=
  if s = 0 then (p.factorial : ℚ) *
    ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset,
      (if reg.right 0 then frontInt q K reg 0 ((q+1)*p+y) else 0)
  else 0

theorem feePlus_le_int (q K s p y : ℕ) : feePlus q K s p y ≤ feeInt q K s p y := by
  unfold feePlus feeInt
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun reg _ => sum_le_sum fun r _ =>
    sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  exact mul_le_mul (frontAll_le_int ..) (rearPlus_le_int ..) (rearPlus_nonneg ..)
    (frontInt_nonneg ..)

theorem feeUnit_le_int (q K s p y : ℕ) : feeUnit q K s p y ≤ feeUnitInt q K s p y := by
  unfold feeUnit feeUnitInt
  split_ifs
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun reg _ => ?_) (Nat.cast_nonneg _)
    split_ifs
    · exact frontAll_le_int ..
    · exact le_rfl
  · exact le_rfl

theorem feeInt_nonneg (q K s p y : ℕ) : 0 ≤ feeInt q K s p y :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (frontInt_nonneg ..) (rearInt_nonneg ..))

theorem feeUnitInt_nonneg (q K s p y : ℕ) : 0 ≤ feeUnitInt q K s p y := by
  unfold feeUnitInt
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun reg _ => by
      split_ifs
      · exact frontInt_nonneg ..
      · exact le_rfl)
  · exact le_rfl

/-! ### The fine region: per-mask ticket integers with decidable pooling -/

/-- `frontRow` with its pooled class given by a decidable filter. -/
def xClass (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (big : Bool) (l j : ℕ) : ℕ :=
  if 13 ≤ q ∧ big then
    ((univ : Finset (Fin 4 × Mask)).filter fun x => x.2 ∈ first x.1 ∧ x.2.card = m.card).sup
      fun x => initialRows q x.1 K x.2 big l 0 j
  else initialRows q d K m big l 0 j

theorem frontRow_le_xClass (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (big : Bool) (l j : ℕ) :
    frontRow q d K m big l j ≤ xClass q d K m big l j := by
  unfold frontRow xClass
  split_ifs
  · unfold ceilingOn
    apply Finset.sup_le
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hx' := hx.2
    exact Finset.le_sup (f := fun x : Fin 4 × Mask => initialRows q x.1 K x.2 big l 0 j)
      (mem_filter.mpr ⟨mem_univ _, hx'.1, hx'.2⟩)
  · exact le_rfl

/-- `backRow` with its pooled class given by a decidable filter. -/
def zClass (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) : ℕ :=
  if 13 ≤ q ∧ (big ∨ 4 ≤ s) then
    ((univ : Finset (Fin 12 × Mask)).filter fun x =>
        MenuDP.allowed q (x.1.val, x.2) ∧ lastKey (x.1.val, x.2) = lastKey (n % 12, v)).sup
      fun x => finalRows q x.1.val x.2 big e s j
  else finalRows q n v big e s j

theorem backRow_le_zClass (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) :
    backRow q n v big s e j ≤ zClass q n v big s e j := by
  unfold backRow zClass
  split_ifs
  · unfold ceilingOn
    apply Finset.sup_le
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hx' := hx.2
    exact Finset.le_sup (f := fun x : Fin 12 × Mask => finalRows q x.1.val x.2 big e s j)
      (mem_filter.mpr ⟨mem_univ _, hx'.1, hx'.2⟩)
  · exact le_rfl

def frontMaskInt (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (reg : Region) (r i : ℕ) : ℚ :=
  ∑ a ∈ range (q+1), ∑ e ∈ range (a+1),
    if i = (q+1)*a+(e-r) then (xClass q d K m reg.high a e : ℚ) / MenuDP.factor a 0 * leftWeight reg r a e
    else 0

def rearMaskInt (q n : ℕ) (v : Mask) (reg : Region) (s r i : ℕ) : ℚ :=
  ∑ e ∈ range (q+1), ∑ j ∈ range (e+1),
    if i = (q+1)*(e-s-r)+j then
      (zClass q (lateClass v n) v reg.high s e j : ℚ) / MenuDP.factor e s * rightWeight reg s r e j
    else 0

theorem frontMaskInt_nonneg (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (reg : Region) (r i : ℕ) :
    0 ≤ frontMaskInt q d K m reg r i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (factorOk _ _).le) (Nat.cast_nonneg _)
    · exact le_rfl

theorem rearMaskInt_nonneg (q n : ℕ) (v : Mask) (reg : Region) (s r i : ℕ) :
    0 ≤ rearMaskInt q n v reg s r i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (factorOk _ _).le) (Nat.cast_nonneg _)
    · exact le_rfl

theorem sharedP_le_int (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (reg : Region) (r i : ℕ) :
    (sharedRaw.expand.P q d K m reg r).coeff i ≤ frontMaskInt q d K m reg r i := by
  change (leftFeature reg q r (sharedRaw.F q d K m reg.high)).coeff i ≤ _
  unfold leftFeature feature frontMaskInt
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  refine sum_le_sum fun a _ => sum_le_sum fun e _ => ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (factorOk _ _).le
    exact_mod_cast frontRow_le_xClass q d K m reg.high a e
  · exact le_rfl

theorem sharedT_le_int (q : ℕ) (d : Fin 4) (n : ℕ) (v : Mask) (reg : Region) (s r i : ℕ) :
    (sharedRaw.expand.T q d n v reg s r).coeff i ≤ rearMaskInt q n v reg s r i := by
  change (rightFeature reg q s r (sharedRaw.G q (lateClass v n) v reg.high s)).coeff i ≤ _
  unfold rightFeature feature rearMaskInt
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  refine sum_le_sum fun e _ => sum_le_sum fun j _ => ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    change (backRow q (lateClass v n) v reg.high s e j : ℚ) / MenuDP.factor e s ≤ _
    refine div_le_div_of_nonneg_right ?_ (factorOk _ _).le
    exact_mod_cast backRow_le_zClass q (lateClass v n) v reg.high s e j
  · exact le_rfl

/-- The fine fee with per-mask ticket integers. -/
def feeFineInt (q : ℕ) (d : Fin 4) (m v : Mask) (K h s p y : ℕ) : ℚ :=
  (p.factorial : ℚ) * ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
    ∑ x ∈ antidiagonal ((q+1)*p+y),
      frontMaskInt q d K m reg r x.1 * rearMaskInt q (limitOf q h) v reg s r x.2

theorem fee_le_fineInt (q : ℕ) (d : Fin 4) (m v : Mask) (K h s p y : ℕ) :
    fee q d m v K h s p y ≤ feeFineInt q d m v K h s p y := by
  unfold fee feeFineInt
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun reg _ => sum_le_sum fun r _ => ?_)
    (Nat.cast_nonneg _)
  rw [Polynomial.coeff_mul]
  refine sum_le_sum fun x _ => ?_
  exact mul_le_mul (sharedP_le_int ..) (sharedT_le_int ..) (sharedT_nonneg ..)
    (frontMaskInt_nonneg ..)

theorem feeFineInt_nonneg (q : ℕ) (d : Fin 4) (m v : Mask) (K h s p y : ℕ) :
    0 ≤ feeFineInt q d m v K h s p y :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (frontMaskInt_nonneg ..) (rearMaskInt_nonneg ..))

#print axioms fee_le_fineInt

#print axioms feePlus_le_int
#print axioms feeUnit_le_int

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
