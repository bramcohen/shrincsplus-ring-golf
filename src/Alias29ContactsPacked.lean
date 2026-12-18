import Alias29ContactsHistogram
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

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
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
