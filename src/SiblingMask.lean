import SiblingRate
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local irreducible] edge Joint.read wire lowPos lastBit headPattern bucket alignedBit

namespace Both
variable (i : Fin 31) {q : ℕ} (x : Phys) (w : Fin q → Path)

def hitSet (B : Fin q → Path) :=
  univ.filter fun j => touches i x (B j)



def factor (S : Finset (Fin q)) (j : Fin q) (v : Path) : ℚ :=
  if j ∈ S then if bucket x (w j) v ∧ touches i x v then 1 else 0
  else if bucket x (w j) v ∧ ¬ touches i x v then 1 else 0

theorem maskProd (S : Finset (Fin q)) (B : Fin q → Path) :
    (∏ j, factor i x w S j (B j)) = if inside x w B ∧ hitSet i x B=S then 1 else 0 := by
  by_cases a : inside x w B
  · simp only [a,true_and]
    split
    · rename_i h
      subst S
      apply prod_eq_one
      intro j _
      by_cases b : touches i x (B j) <;> simp [factor,hitSet,b,a j]
    · rename_i h
      have ne : ∃ j, ¬(j ∈ hitSet i x B ↔ j ∈ S) := by
        by_contra! eq
        exact h (Finset.ext eq)
      obtain ⟨j,hj⟩ := ne
      apply prod_eq_zero (mem_univ j)
      simp only [hitSet,mem_filter,mem_univ,true_and] at hj
      unfold factor
      split_ifs <;> first | rfl | tauto
  · rw [if_neg (fun h => a h.1)]
    obtain ⟨j,h⟩ := not_forall.mp a
    apply prod_eq_zero (mem_univ j)
    simp [factor,h]

theorem maskLaw (S : Finset (Fin q)) :
    umean (Fin q → Path) (fun B => if inside x w B ∧ hitSet i x B=S then 1 else 0) =
      weight (fun j => contactRate i x (bucket x (w j))) univ S := by
  simp_rw [←maskProd]
  rw [Rank.product (factor i x w S)]
  have h (j : Fin q) : umean Path (factor i x w S j) =
      if j ∈ S then (contactRate i x (bucket x (w j))).2 else (contactRate i x (bucket x (w j))).1 := by
    unfold factor contactRate
    by_cases e : j ∈ S
    · simp only [e,if_true]
    · simp only [e,if_false]
  simp_rw [h]
  rw [prod_ite,weight,show univ.filter (fun j : Fin q => j ∉ S) = univ \ S by ext; simp,
    show univ.filter (fun j : Fin q => j ∈ S) = S by ext; simp]

theorem priced (g : ℕ → ℚ) :
    umean (Fin q → Path) (fun B => if inside x w B then g (hitSet i x B).card else 0) =
      totalCost univ (fun j => contactRate i x (bucket x (w j))) g := by
  have e (B : Fin q → Path) : (if inside x w B then g (hitSet i x B).card else 0) =
      ∑ S : Finset (Fin q), (if inside x w B ∧ hitSet i x B=S then (1:ℚ) else 0)*g S.card := by
    by_cases a : inside x w B <;> simp [a,ite_mul]
  simp_rw [e]
  rw [umean_sum]
  simp_rw [umean_mul_right,maskLaw,totalCost,powerset_univ]

theorem contactCount (B : Fin (load i) → Path) :
    TrioCross.contacts i x B = hitSet i x B := by
  ext j
  rw [hitSet,mem_filter]
  simp only [TrioCross.contacts,TrioCross.hits,touches,mem_union,mem_filter,mem_univ,true_and]

theorem validRate (v : Path) :
    (contactRate i x (bucket x v)).1 + (contactRate i x (bucket x v)).2 ≤ mass (headPattern x v) ∧
    0 ≤ (contactRate i x (bucket x v)).1 ∧ 0 ≤ (contactRate i x (bucket x v)).2 := by
  unfold contactRate
  refine ⟨?_,umean_nonneg (fun t => by split <;> norm_num),umean_nonneg (fun t => by split <;> norm_num)⟩
  rw [←umean_add]
  apply le_trans _ (Joint.one (headPattern x v))
  apply umean_mono
  intro t
  by_cases a : bucket x v t
  · rw [Joint.hit,if_pos (toWire (realizesHead x v t a))]
    simp only [a,true_and]
    split <;> simp_all
  · simp only [a,false_and,if_false,zero_add,Joint.hit]
    split <;> norm_num

theorem bothPaid (hi : layer i = 0) (hx : border x)
    (v : Fin (load i) → Path) (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    umean (Fin (load i) → Path) (fun B => if inside x v B then g (TrioCross.contacts i x B).card else 0) ≤
      (∏ j, rolled x (v j) 42) *
        totalCost univ (fun j => bern (2 * occupancyRate (timeLeft x hx (v j)))) g := by
  simp_rw [contactCount]
  rw [priced]
  let p := fun j => 2 * occupancyRate (timeLeft x hx (v j))
  have prob (j) : 0 ≤ p j ∧ p j ≤ 1 := by
    unfold p occupancyRate
    split_ifs <;> norm_num
  refine jointDomination univ _ (fun j => rolled x (v j) 42) p ?_ ?_ ?_ (fun j _ => prob j) _ nn inc
  · exact fun j _ => (validRate i x (v j)).1.trans (headPaid x (v j))
  · intro j _
    rw [doubleHit i hi]
    apply (mul_le_mul_of_nonneg_left (byAge x hx (v j)).choose_spec.2.2.2 (by norm_num : (0:ℚ) ≤ 2)).trans
    change 2 * (_ * occupancyRate (timeLeft x hx (v j))) ≤ _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (headPaid _ _) (prob j).1
  · exact fun j _ => (validRate i x (v j)).2

#print axioms bothPaid
end Both
end
end Short2755.Primary.Trio.Track
