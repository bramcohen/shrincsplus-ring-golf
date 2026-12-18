import Alias29ContactsSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Frame
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 9500

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
  {b : ℕ} (u : ℕ) (o : Overlay b g)

def older := (((univ \ centers g) \ group b 1 g) \ group b 2 g) \ o.z

theorem olderEq (j : H) : j ∈ older o ↔
    (g j).age b ≠ 0 ∧ (g j).age b ≠ 1 ∧ (g j).age b ≠ 2 ∧ j ∉ o.z := by
  simp only [older,mem_sdiff,centers,group,mem_filter,mem_univ,true_and,
    ←Stage.atZero (o.past j),and_assoc]

theorem olderCard : (older o).card =
    Fintype.card H - o.count.k - o.count.x - o.count.y - o.count.z := by
  have a : group b 1 g ⊆ univ \ centers g := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp [centers,←Stage.atZero (o.past j),h]
  have c : group b 2 g ⊆ (univ \ centers g) \ group b 1 g := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp [centers,group,←Stage.atZero (o.past j),h]
  have d : o.z ⊆ ((univ \ centers g) \ group b 1 g) \ group b 2 g := by
    intro j hj
    have h := o.older j hj
    simp [centers,group,←Stage.atZero (o.past j)]
    omega
  rw [older,card_sdiff_of_subset d,card_sdiff_of_subset c,card_sdiff_of_subset a,
    card_sdiff_of_subset (subset_univ _),card_univ]
  rfl

variable {R : Type} [CommSemiring R] (ι : ℚ →+* R) (E L : R)

def cell (s : Finset H) (v : R) (j : H) := if j ∈ s then v else 1
theorem prodCell (s : Finset H) (v : R) : (∏ j, cell s v j) = v^s.card := by
  simp only [cell,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

def yFactor (m : Bool) := 1 + ι (if m then 1/1024 else 1/2048) * L
def zFactor (m : Bool) := 1 + ι (if m then 1/1024 else 1/2048) * E +
  ι (if m then 1/1024 else 1/2048) * L
def oldFactor (u b : ℕ) := 1 + ι (startRate u b)*E + ι (startRate u b)*L

theorem expanded (j : H) :
    (∑ z ∈ alphabet (g j), weightAt u o ι E L j z) =
    if (g j).live then 1 else
    1 + ι (Stage.price u b (o.bin j) (o.tagAt j) false) * E +
      ι (Stage.price u b (o.bin j) (o.tagAt j) true) * L := by
  by_cases h : (g j).live=true
  · have k := (Stage.atZero (o.past j)).mpr h
    have n : j ∉ o.z := fun a => by have := o.older j a;omega
    simp [alphabet,weightAt,token,h,Overlay.bin,n,k,Stage.price]
  simp [alphabet,weightAt,token,h,add_assoc]

theorem localFactor (j : H) :
    (∑ z ∈ alphabet (g j), weightAt u o ι E L j z) =
      cell (group b 2 g \ marks b 2 g) (yFactor ι L false) j *
      cell (marks b 2 g) (yFactor ι L true) j *
      cell (o.z \ o.tag) (zFactor ι E L false) j *
      cell o.tag (zFactor ι E L true) j *
      cell (older o) (oldFactor ι E L u b) j := by
  rw [expanded]
  simp only [cell,olderEq,mem_sdiff,marks,group,mem_filter,mem_univ,true_and,
    ←Stage.atZero (o.past j),Overlay.bin,Overlay.tagAt]
  by_cases k : j ∈ o.z
  · have h := o.older j k
    have a : (g j).age b ≠ 0 := by omega
    have d : (g j).age b ≠ 2 := by omega
    by_cases t : j ∈ o.tag <;> simp [k,a,d,t,Stage.price,zFactor]
  have t : j ∉ o.tag := fun e => k (o.member e)
  have e : (g j).age b ≠ 3 := fun q => k (o.recent (by simp [group,q]))
  have h : (g j).age b=0 ∨ (g j).age b=1 ∨ (g j).age b=2 ∨ 4 ≤ (g j).age b := by omega
  rcases h with h|h|h|h
  · simp [k,h,t]
  · simp [k,h,t,Stage.price]
  · cases a : (g j).tagged <;> simp [k,h,t,a,Stage.price,yFactor]
  simp [k,t,Stage.price,oldFactor,show (g j).age b ≠ 0 by omega,
    show (g j).age b ≠ 1 by omega,show (g j).age b ≠ 2 by omega,
    show ¬(g j).age b < 4 by omega]

theorem selectionSeries :
    (∑ a : Frame g, ι (a.selection b u o) * (E^Fintype.card a.Early * L^Fintype.card a.Late)) =
    yFactor ι L false ^ (o.count.y-o.count.ty) * yFactor ι L true ^ o.count.ty *
    zFactor ι E L false ^ (o.count.z-o.count.tz) * zFactor ι E L true ^ o.count.tz *
    oldFactor ι E L u b ^ (Fintype.card H-o.count.k-o.count.x-o.count.y-o.count.z) := by
  rw [generating]
  simp_rw [localFactor,prod_mul_distrib,prodCell]
  rw [card_sdiff_of_subset (show marks b 2 g ⊆ group b 2 g from filter_subset ..),
    card_sdiff_of_subset o.member,olderCard]
  rfl

#print axioms selectionSeries
end
end Short2755.Primary.RootGame.Alias29.Reentry.Frame
