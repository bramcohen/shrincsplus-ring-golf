import SourceFeeGrid2752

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

namespace FoldFees

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

def priceTick (c i : ℕ) : ℕ :=
  if 6 ≤ c then (if i = 0 then 2^74 else 0) else tGrid c i

theorem grid_eq (c i : ℕ) :
    gridPrice c i = (priceTick c i : ℚ) * 256^i / 2^74 := by
  by_cases h : 6 ≤ c
  · by_cases hi : i = 0 <;> norm_num [gridPrice,priceTick,pulse0,h,hi]
  · simp [gridPrice,priceTick,h]

def coefficient (c y A B C u v w : ℕ) :=
  A.choose u * B.choose v * C.choose w * 8^u * 4^v *
    8^(A+B+C-(u+v+w)) * priceTick c (y+u+v+w)

def contracted (c y A B C : ℕ) :=
  ∑ u ∈ range (A+1), ∑ v ∈ range (B+1), ∑ w ∈ range (C+1),
    coefficient c y A B C u v w

theorem term_eq (c y A B C u v w : ℕ) (h : u+v+w ≤ A+B+C) :
    (A.choose u : ℚ) * (8/2048)^u * ((B.choose v : ℚ) * (4/2048)^v *
      ((C.choose w : ℚ) * (1/2048)^w * gridPrice c (y+u+v+w))) =
    (coefficient c y A B C u v w : ℚ) * 256^y / (2^74 * 8^(A+B+C)) := by
  have split : (8 : ℚ)^(A+B+C) = 8^(A+B+C-(u+v+w)) * 8^(u+v+w) := by
    rw [← pow_add,Nat.sub_add_cancel h]
  rw [grid_eq,split,show (2048 : ℚ) = 8 * 256 by norm_num]
  simp only [coefficient,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,mul_pow,one_pow,
    pow_add]
  field_simp
  <;> ring

theorem thermal_eq (q K j b c p l s y : ℕ)
    (hj : j ≤ K) (hc : c ≤ j+b) (hs : s ≤ K-j)
    (hl : l ≤ q-K-b-p) (hq : K+b+p ≤ q) :
    thermalGrid q K j b c p l s y =
      (contracted c y (j+b-c) (K-j-s+l) (q-K-b-p-l) : ℚ) * 256^y /
        (2^74 * 8^(q-c-p-s)) := by
  have ha : min (K+b-c+l-s) (j+b-c) = j+b-c := by omega
  have hb : K+b-c+l-s-(j+b-c) = K-j-s+l := by omega
  have hd : q-c-(p+s)-(K+b-c+l-s) = q-K-b-p-l := by omega
  have hn : q-c-p-s = (j+b-c)+(K-j-s+l)+(q-K-b-p-l) := by omega
  rw [thermalGrid_closed,ha,hb,hd,hn]
  simp only [contracted,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun w hw => ?_
  simp only [mem_range] at hu hv hw
  exact term_eq c y (j+b-c) (K-j-s+l) (q-K-b-p-l) u v w (by omega)

def cellShift (q a p : ℕ) := 138 + 3*q + 2*a - p
def fullShift (q a p b : ℕ) := 202 + 8*b + 2*a + 3*q - p

theorem align (U R q a p c s y : ℕ) (hs : s ≤ a) (hc : c+p+s ≤ q) :
    ((U : ℚ) / 2^(bits s p y) * 2048^p) *
      ((R : ℚ) * 256^y / (2^74 * 8^(q-c-p-s))) / 2048^p =
    (↑(U * R * 8^c * 4^(a-s)) : ℚ) / 2^(cellShift q a p) := by
  let d := 138 + 5*s + 2*p + 3*(q-c-p-s)
  have h₁ : (2 : ℚ)^(bits s p y) * (2^74 * 8^(q-c-p-s)) = 256^y * 2^d := by
    rw [show (8 : ℚ) = 2^3 by norm_num,show (256 : ℚ) = 2^8 by norm_num]
    simp only [← pow_mul,← pow_add]
    congr 1
    unfold bits d
    omega
  have h₂ : (2 : ℚ)^(cellShift q a p) = 8^c * 4^(a-s) * 2^d := by
    rw [show (8 : ℚ) = 2^3 by norm_num,show (4 : ℚ) = 2^2 by norm_num]
    simp only [← pow_mul,← pow_add]
    congr 1
    unfold cellShift d
    omega
  calc
    _ = (U : ℚ) * R * 256^y / (2^(bits s p y) * (2^74 * 8^(q-c-p-s))) := by
      field_simp
      <;> ring
    _ = _ := by
      rw [h₁,h₂]
      push_cast
      field_simp
      <;> ring

theorem normalized (N D q K j b c p l s y : ℕ)
    (hj : j ≤ K) (hc : c ≤ j+b) (hs : s ≤ K-j)
    (hl : l ≤ q-K-b-p) (hq : K+b+p ≤ q) :
    restored N D s p y * thermalGrid q K j b c p l s y / 2048^p =
      (↑(feeGrid N (D+11*p) (bits s p y) *
        contracted c y (j+b-c) (K-j-s+l) (q-K-b-p-l) *
        8^c * 4^(K-j-s)) : ℚ) / 2^(cellShift q (K-j) p) := by
  rw [thermal_eq q K j b c p l s y hj hc hs hl hq]
  exact align _ _ q (K-j) p c s y hs (by omega)

theorem fits (q a p b : ℕ) (hq : q ≤ 28) (h : a+b ≤ q) :
    fullShift q a p b ≤ 510 := by
  unfold fullShift
  omega

theorem lanes (U V Z q a p b : ℕ) (hq : q ≤ 28) (h : a+b ≤ q) (hp : p ≤ q) :
    ((U : ℚ) / 2^32) * ((V : ℚ) / 2^(32+8*b)) *
      ((Z : ℚ) / 2^(cellShift q a p)) =
    (↑(U*V*Z*2^(512-fullShift q a p b)) : ℚ) / 2^512 := by
  have he := fits q a p b hq h
  have exp : (2 : ℚ)^512 = 2^32 * 2^(32+8*b) * 2^(cellShift q a p) *
      2^(512-fullShift q a p b) := by
    simp only [← pow_add]
    congr 1
    unfold fullShift cellShift at *
    omega
  rw [exp]
  push_cast
  field_simp
  <;> ring

def roundedPrices : Prices where
  plus q K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * coarse q K s p y * thermalGrid q K j b c p l s y
  empty q K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * emptyRear q K s p y * thermalGrid q K j b c p l s y
  fine q d m v K j b c p l := ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * FoldFees.fine q d m v K (j+b) s p y *
      thermalGrid q K j b c p l s y

theorem valid : roundedPrices.Valid := by
  refine ⟨fun q K j b c p l h => (intPrices_valid.1 q K j b c p l h).trans ?_,
    fun q K j b c p l => (intPrices_valid.2.1 q K j b c p l).trans ?_,
    fun q d m v K j b c p l hm h => (intPrices_valid.2.2 q d m v K j b c p l hm h).trans ?_⟩
  · refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coarse_le q K s p y) (Nat.cast_nonneg _))
      (thermalGrid_nonneg ..)
  · refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (empty_le q K s p y) (Nat.cast_nonneg _))
      (thermalGrid_nonneg ..)
  · refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fine_le q d m v K (j+b) s p y) (Nat.cast_nonneg _))
      (thermalGrid_nonneg ..)

theorem upper (t : Fin 28) (lo : 3 ≤ t.val+1) :
    commonPairRow t ≤ commonPairRowP roundedPrices t :=
  commonPairRow_le_P valid t lo

abbrev RawFee := ℕ → ℕ → ℕ × ℕ

def cellNat (F : RawFee) (q K j b c p l : ℕ) : ℕ :=
  ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    (K-j).descFactorial s *
      (feeGrid (F s y).1 ((F s y).2+11*p) (bits s p y) *
        contracted c y (j+b-c) (K-j-s+l) (q-K-b-p-l) * 8^c * 4^(K-j-s))

def cellRat (F : RawFee) (q K j b c p l : ℕ) : ℚ :=
  ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
    ((K-j).descFactorial s : ℚ) * restored (F s y).1 (F s y).2 s p y *
      thermalGrid q K j b c p l s y

theorem cell_eq (F : RawFee) (q K j b c p l : ℕ)
    (hj : j ≤ K) (hc : c ≤ j+b) (hl : l ≤ q-K-b-p) (hq : K+b+p ≤ q) :
    cellRat F q K j b c p l / 2048^p =
      (cellNat F q K j b c p l : ℚ) / 2^(cellShift q (K-j) p) := by
  simp only [cellRat,cellNat,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc,mul_div_assoc,
    normalized _ _ q K j b c p l s y hj hc (Nat.lt_succ_iff.mp (mem_range.mp hs)) hl hq,
    ← mul_div_assoc,← Nat.cast_mul]

def raw (q : ℕ) (d : Fin 4) (m v : Mask) (K j b p : ℕ) : RawFee :=
  if 5 ≤ K ∨ 6 ≤ j+b then
    if v = ∅ then fun s y =>
      (feeUnitNum q (fun reg => foldedXMax q K reg.high) s p y,42*q)
    else fun s y =>
      (feeNum q (fun reg => foldedXMax q K reg.high)
        (fun reg => foldedZMax q reg.high s) s p y,84*q+11*s)
  else fun s y =>
    (feeNum q (fun reg => foldedXClass q d K m reg.high)
      (fun reg => foldedZClass q (lateClass v (limitOf q (j+b))) v reg.high s) s p y,
      84*q+11*s)

theorem masks (q : ℕ) (d : Fin 4) (m : Mask) (K j b c p l : ℕ) (D : Mask → ℚ) :
    pairRearP roundedPrices q d m K j b c p l D =
      ∑ v, D v * cellRat (raw q d m v K j b p) q K j b c p l := by
  unfold pairRearP
  by_cases h : 5 ≤ K ∨ 6 ≤ j+b
  · rw [if_pos h,← Finset.add_sum_erase _ _ (mem_univ (∅ : Mask)),Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
    · rw [raw,if_pos h,if_pos rfl]
      <;> rfl
    · intro v hv
      rw [raw,if_pos h,if_neg (mem_erase.mp hv).1]
      <;> rfl
  · rw [if_neg h,splitRear_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [raw,if_neg h]
    <;> rfl

theorem rear_eq (q : ℕ) (d : Fin 4) (m : Mask) (K j b c p l : ℕ) (D : Mask → ℚ)
    (hj : j ≤ K) (hc : c ≤ j+b) (hl : l ≤ q-K-b-p) (hq : K+b+p ≤ q) :
    pairRearP roundedPrices q d m K j b c p l D / 2048^p =
      ∑ v, D v * ((cellNat (raw q d m v K j b p) q K j b c p l : ℚ) /
        2^(cellShift q (K-j) p)) := by
  rw [masks,Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => by rw [mul_div_assoc,cell_eq _ _ _ _ _ _ _ _ hj hc hl hq]

def bill (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : ℚ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1),
      peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      ∑ c ∈ range (j+b+1), ∑ v,
        peak (fun t => D v j b t c) b *
          ((cellNat (raw q d m v (k+n) j b p) q (k+n) j b c p l : ℚ) /
            2^(cellShift q (k+n-j) p))
  else 0

theorem bill_eq (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) (h : k+n+b+p+l ≤ q) :
    pairBillP roundedPrices q d m A D k n b p l / 2048^p = bill q d m A D k n b p l := by
  unfold pairBillP bill
  split_ifs
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_div_assoc,Finset.sum_div]
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
    intro c hc
    exact rear_eq _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_iff.mp (mem_range.mp hj))
      (Nat.lt_succ_iff.mp (mem_range.mp hc)) (by omega) (by omega)
  · exact zero_div _

def grouped (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    (picks N (s.base.two+s.base.three) (s.two+s.three) r : ℚ) *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (i+1), (picks i i s.one a : ℚ) *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) *
      bill q d m A D k n b (r-n+a-b) (i-a)

theorem grouped_eq (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) (hs : s.base.lit+s.base.one ≤ q) :
    pairGroupedP roundedPrices q d A D s = grouped q d A D s := by
  dsimp only [pairGroupedP,grouped]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r hr => ?_
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro n hn
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro a ha
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro b hb
  simp only [mem_range] at hr hn ha hb
  rw [mul_div_assoc]
  refine congrArg₂ (· * ·) rfl (bill_eq _ _ _ _ _ _ _ _ _ _ ?_)
  omega

def aTick (P : Shelf) (u : ℕ) (b : Fin 11) (m : Mask) (k n t j : ℕ) (z : Bool) :=
  if z ∧ j=k+n then 0 else
    splitPrice (P u b 0) (P u b 2) (decide (t=0)) b.val (2^500) (k+n) (n-t) t j (maskSlot m) z

def dTick (E : Catalogue) (v : Mask) (k n t j : ℕ) :=
  finalCost E 8 (2^500) (k+n) (n-t) t j (maskSlot v)

def peakNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => max (peakNat f n) (f (n+1))

theorem aTick_eq (P : Shelf) (u : ℕ) (b : Fin 11) (m : Mask) (k n t j : ℕ) (z : Bool) :
    lanes P (2^500) u b m k n t j z = (aTick P u b m k n t j z : ℚ) / 2^500 := by
  unfold lanes aTick
  split <;> simp

theorem dTick_eq (E : Catalogue) (v : Mask) (k n t j : ℕ) :
    finalLane E (2^500) v k n t j = (dTick E v k n t j : ℚ) / 2^500 := by
  simp only [finalLane,dTick,Nat.cast_pow,Nat.cast_ofNat]

theorem peak_eq (f : ℕ → ℕ) (n : ℕ) :
    peak (fun i => (f i : ℚ) / 2^500) n = (peakNat f n : ℚ) / 2^500 := by
  induction n with
  | zero =>
    rw [peak,peakNat]
    exact max_eq_right (by positivity)
  | succ n ih =>
    rw [peak,peakNat,ih]
    rcases le_total (peakNat f n) (f (n+1)) with h | h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr h) (by positivity : (0 : ℚ) ≤ 2^500))]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr h) (by positivity : (0 : ℚ) ≤ 2^500))]

def frontPeak (P : Shelf) (u : ℕ) (m : Mask) (k n j : ℕ) :=
  peakNat (fun t => aTick P u 7 m k n t j false + aTick P u 7 m k n t j true) n

def rearPeak (E : Catalogue) (v : Mask) (j b c : ℕ) :=
  peakNat (fun t => dTick E v j b t c) b

theorem frontPeak_eq (P : Shelf) (u : ℕ) (m : Mask) (k n j : ℕ) :
    peak (fun t => lanes P (2^500) u 7 m k n t j false +
      lanes P (2^500) u 7 m k n t j true) n =
    (frontPeak P u m k n j : ℚ) / 2^500 := by
  unfold frontPeak
  rw [← peak_eq]
  simp only [aTick_eq,Nat.cast_add,add_div]

theorem rearPeak_eq (E : Catalogue) (v : Mask) (j b c : ℕ) :
    peak (fun t => finalLane E (2^500) v j b t c) b =
    (rearPeak E v j b c : ℚ) / 2^500 := by
  unfold rearPeak
  rw [← peak_eq]
  simp only [dTick_eq]

end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
