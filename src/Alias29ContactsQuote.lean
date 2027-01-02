import Alias29ContactsKeys
import Alias29Guard
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
section
open Finset Contacts Contacts.Masks
open scoped Classical
section
variable {I K : Type} [DecidableEq K]
def coeff (s : Finset I) (w : I → ℚ) (key : I → K) (k : K) :=
  ∑ i ∈ s with key i=k, w i

def grouped (s : Finset I) (w : I → ℚ) (key : I → K) :=
  (s.image key).filter (fun k => coeff s w key k ≠ 0)

theorem foldKeys (s : Finset I) (w : I → ℚ) (key : I → K) (f : K → ℚ) :
    (∑ i ∈ s, w i * f (key i)) = ∑ k ∈ grouped s w key, coeff s w key k * f k := by
  have e : (∑ i ∈ s, w i * f (key i)) = ∑ k ∈ s.image key, coeff s w key k * f k := by
    rw [← sum_fiberwise_of_maps_to (fun i => mem_image_of_mem key (s:=s) (a:=i))]
    apply sum_congr rfl
    intro k _
    rw [coeff,sum_mul]
    apply sum_congr rfl
    intro i m
    rw [(mem_filter.mp m).2]
  rw [e]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro k m n
  have z : coeff s w key k = 0 := by
    by_contra h
    exact n (mem_filter.mpr ⟨m,h⟩)
  rw [z,zero_mul]

theorem foldPair (s : Finset I) (w : I → ℚ) (key : I → K) (f : K → K → ℚ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * f (key i) (key j)) =
    ∑ u ∈ grouped s w key, ∑ v ∈ grouped s w key,
      coeff s w key u * coeff s w key v * f u v := by
  simp only [mul_assoc,←mul_sum]
  have e (i : I) := foldKeys s w key (f (key i))
  simp_rw [e]
  exact foldKeys s w key (fun u => ∑ v ∈ grouped s w key, coeff s w key v * f u v)

abbrev Row := Column × Mask
abbrev Bitmap := Site → Finset Column
def marks (i : Row) (d : Site) : Finset Column :=
  if d ∈ insert (0 : Site) shifts then
    univ.filter (fun j => ¬avoids (realize d j) (realize 0 i.1) i.2)
  else ∅
def bitmapKey (b : Bitmap) : HitKey := ((b 0).card,∑ d ∈ shifts, (b d).card)
def bothKey (b c : Bitmap) := bitmapKey (fun d => b d ∪ c d)

theorem bitmapOne (i : Row) : bitmapKey (marks i) = oneKey i.1 i.2 := by
  unfold bitmapKey oneKey keyOf
  apply Prod.ext
  · simp [marks,hitsAt]
  · simp only; refine sum_congr rfl fun d h => ?_
    simp [marks,hitsAt,h]

theorem bitmapTwo (i j : Row) : bothKey (marks i) (marks j) = twoKey i.1 j.1 i.2 j.2 := by
  have e (d : Site) (m : d ∈ insert (0 : Site) shifts) : (marks i d ∪ marks j d).card =
      hitsAt realize (fun a => avoids a (realize 0 i.1) i.2 ∧ avoids a (realize 0 j.1) j.2) d := by
    unfold hitsAt
    congr 1
    ext u
    simp [marks,m];tauto
  exact Prod.ext (e 0 (mem_insert_self ..))
    (sum_congr rfl (fun d h => e d (mem_insert_of_mem h)))

#print axioms foldPair
#print axioms bitmapTwo
end

def rowWeight (i : Row) := uniform i.1 * Masks.sign i.2
def supportBits := grouped univ rowWeight marks
def bitWeight := coeff univ rowWeight marks
def unionKey (c : Bitmap × Bitmap) := bothKey c.1 c.2
def productWeight (c : Bitmap × Bitmap) := bitWeight c.1 * bitWeight c.2

variable {H : Type} [Fintype H]
def factor (a p : H → ℚ) (k : HitKey) := ∏ h, price k (a h) (p h)

def packedOne (a p : H → ℚ) :=
  ∑ k ∈ grouped supportBits bitWeight bitmapKey,
    coeff supportBits bitWeight bitmapKey k * factor a p k

def packedPair (a p : H → ℚ) :=
  ∑ k ∈ grouped (supportBits ×ˢ supportBits) productWeight unionKey,
    coeff (supportBits ×ˢ supportBits) productWeight unionKey k * factor a p k

theorem onePack (x : Site) (a p : H → ℚ) : singlePrice x a p = packedOne a p := by
  unfold packedOne
  rw [←foldKeys]
  have e := foldKeys univ rowWeight marks (fun b => factor a p (bitmapKey b))
  refine Eq.trans ?_ e
  rw [Fintype.sum_prod_type]
  unfold singlePrice
  simp_rw [onePrice,bitmapOne,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro m _
  exact (mul_assoc _ _ _).symm

theorem pairPack (x : Site) (a p : H → ℚ) : pairPrice x a p = packedPair a p := by
  unfold packedPair
  rw [←foldKeys,sum_product]
  have e := foldPair univ rowWeight marks (fun b c => factor a p (bothKey b c))
  refine Eq.trans ?_ e
  have rows (f : Row → ℚ) : ∑ i,f i = ∑ t : Column, ∑ m : Mask, f (t,m) := Fintype.sum_prod_type f
  simp_rw [rows,bitmapTwo]
  unfold pairPrice
  simp_rw [twoPrice,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
  unfold factor rowWeight
  ring

variable [DecidableEq H]
theorem physicalPacked (x : Site) (w : H → Site → ℚ) (a p : H → ℚ)
    (b : ∀ h, Bounds x (w h) (a h) (p h)) :
    moment x w 1 ≤ packedOne a p ∧ moment x w 2 ≤ packedPair a p := by
  rw [←onePack x,←pairPack x]
  exact boundsBoth x w a p b

#print axioms physicalPacked
end

open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment Contacts
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H]
abbrev Sample (H : Type) := H → Site × Column

def suffixLaw {x : Site} {w : H → Site → ℚ} {a p : H → ℚ}
    (b : ∀ h, Bounds x (w h) (a h) (p h)) : Law (Sample H) where
  wt t := ∏ h, draws w h (t h)
  pos t := prod_nonneg (fun h _ => div_nonneg ((b h).pos (t h).1) (Nat.cast_nonneg _))
  unit := by
    rw [←Fintype.prod_sum (draws w)]
    exact prod_eq_one (fun h _ => (drawSum (w h)).trans (b h).total)

def fraction (x : Site) (t : Sample H) :=
  Masks.pass uniform (realize x) (fun h => decode h (t h))

omit [Fintype H] [DecidableEq H] in
theorem fractionPos (x : Site) (t : Sample H) : 0 ≤ fraction x t := by
  unfold fraction Masks.pass
  apply sum_nonneg
  intro i _
  apply mul_nonneg (by norm_num [uniform])
  unfold Masks.ind
  split <;> norm_num

theorem suffixMoment {x : Site} {w : H → Site → ℚ} {a p : H → ℚ}
    (b : ∀ h, Bounds x (w h) (a h) (p h)) (d : ℕ) :
    (suffixLaw b).ev (fun i => (fraction x i)^d) = moment x w d := rfl

theorem suffixQuote {x : Site} {w : H → Site → ℚ} {a p : H → ℚ}
    (b : ∀ h, Bounds x (w h) (a h) (p h)) (z y M D : ℚ)
    (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hm : packedOne a p ≤ M) (hd : packedPair a p * z / (4*width) ≤ D) :
    (∀ i : Sample H, 0 ≤ keep M D y * fraction x i ∧ keep M D y * fraction x i ≤ y * fraction x i) ∧
    (suffixLaw b).ev (guardCost (fraction x) z y (keep M D y)) ≤ quote M D y := by
  obtain ⟨first,second⟩ := physicalPacked x w a p b
  apply guardChoice (suffixLaw b) (fraction x) z y M D (fractionPos x) hz hy
  · rw [←suffixMoment b] at first
    simp only [pow_one] at first
    exact first.trans hm
  · rw [suffixMoment]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right second hz)
      (by decide +kernel : 0 ≤ 4*width)).trans hd

#print axioms suffixQuote
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
