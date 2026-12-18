import Alias29ContactsKeys
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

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
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
