import TrioObstacle
namespace Short2755.Primary.Trio.Joint
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def fibre (offset width parent : ℕ) :=
  (range width).filter fun x => (offset+x)%2049 = parent

theorem upper (offset width parent : ℕ) :
    (fibre offset width parent).card ≤ (width+2048)/2049 := by
  refine le_trans (card_le_card_of_injOn (fun x => x/2049)
    (t:=range ((width+2048)/2049)) ?_ ?_) (card_range _).le
  · intro i hi
    simp only [fibre,mem_coe,mem_filter,mem_range] at *
    omega
  · intro i hi j hj e
    simp only [fibre,mem_coe,mem_filter,mem_range] at *
    omega

theorem lower {parent : ℕ} (hp : parent < 2049) (offset width : ℕ) :
    width/2049 ≤ (fibre offset width parent).card := by
  let a := (parent + 2049 - offset%2049)%2049
  have h : (offset+a)%2049 = parent := by unfold a; omega
  have ha : a < 2049 := Nat.mod_lt _ (by decide)
  refine le_trans (card_range (width/2049)).symm.le
    (card_le_card_of_injOn (fun x => a + 2049*x) ?_ ?_)
  · intro i hi
    simp only [fibre,mem_coe,mem_filter,mem_range] at *
    omega
  · intro i hi j hj e
    change a+2049*i=a+2049*j at e
    omega

-- Remove the entire matching-origin interval. It always contains at
-- least floor(width / 2049) hits for any prescribed parent.
def initial (origin width parent : ℕ) :=
  (fibre 0 (16*width) parent).filter fun x => x < origin*width ∨ (origin+1)*width ≤ x

theorem initialUpper {origin parent : ℕ} (ho : origin < 16) (hp : parent < 2049) (width : ℕ) :
    (initial origin width parent).card ≤ (16*width+2048)/2049 - width/2049 := by
  let t := fibre 0 (16*width) parent
  let r := origin * width
  have limit : (origin+1)*width ≤ 16*width := Nat.mul_le_mul_right _ ho
  rw [Nat.succ_mul] at limit
  let matchers := (fibre r width parent).image (fun x => r+x)
  have count : width/2049 ≤ matchers.card := by
    unfold matchers
    rw [card_image_of_injective _ (by intro a b h; exact Nat.add_left_cancel h)]
    exact lower hp _ _
  have member (x : ℕ) (hx : x ∈ matchers) :
      x ∈ t ∧ origin*width ≤ x ∧ x < (origin+1)*width := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    simp only [fibre,mem_filter,mem_range,zero_add,t,r,Nat.succ_mul] at hv ⊢
    omega
  have d : Disjoint (initial origin width parent) matchers := by
    apply disjoint_left.mpr
    intro x h g
    have u := (mem_filter.mp h).2
    have v := member x g
    omega
  have sub : initial origin width parent ∪ matchers ⊆ t :=
    union_subset (filter_subset _ _) (fun _ h => (member _ h).1)
  have a := (card_le_card sub).trans (upper _ _ _)
  rw [card_union_of_disjoint d] at a
  omega

-- Joint masses use the unconditioned numerator after discarding avoidance.
theorem repaired : (Hazard.enter ∩ Hazard.fresh).card * 3840 =
    (univ : Finset Hazard.Labels).card := by
  rw [inter_eq_left.mpr Hazard.rates.1]
  exact Hazard.rates.2.1

#print axioms initialUpper
#print axioms repaired
end Short2755.Primary.Trio.Joint
