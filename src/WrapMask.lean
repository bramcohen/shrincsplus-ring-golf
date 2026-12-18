import WrapPhysical
import Truncate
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

variable {q : ℕ} (x : Phys) (w : Fin q → Path)

def hitSet (B : Fin q → Path) :=
  univ.filter fun j => alignedBit x (lastBit (liftPath x)) (B j)

def inside (B : Fin q → Path) := ∀ j, bucket x (w j) (B j)

def factor (S : Finset (Fin q)) (j : Fin q) (v : Path) : ℚ :=
  if j ∈ S then if bucket x (w j) v ∧ alignedBit x (lastBit (liftPath x)) v then 1 else 0
  else if bucket x (w j) v ∧ ¬ alignedBit x (lastBit (liftPath x)) v then 1 else 0

theorem maskProd (S : Finset (Fin q)) (B : Fin q → Path) :
    (∏ j, factor x w S j (B j)) = if inside x w B ∧ hitSet x B=S then 1 else 0 := by
  by_cases a : inside x w B
  · simp only [a,true_and]
    split
    · rename_i h
      subst S
      apply prod_eq_one
      intro i _
      by_cases b : alignedBit x (lastBit (liftPath x)) (B i) <;> simp [factor,hitSet,b,a i]
    · rename_i h
      have ne : ∃ j, ¬(j ∈ hitSet x B ↔ j ∈ S) := by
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
    umean (Fin q → Path) (fun B => if inside x w B ∧ hitSet x B=S then 1 else 0) =
      weight (fun j => physicalRate x (bucket x (w j))) univ S := by
  simp_rw [←maskProd]
  rw [Rank.product (factor x w S)]
  have h (j : Fin q) : umean Path (factor x w S j) =
      if j ∈ S then (physicalRate x (bucket x (w j))).2 else (physicalRate x (bucket x (w j))).1 := by
    unfold factor physicalRate
    by_cases e : j ∈ S
    · simp only [e,if_true]
    · simp only [e,if_false]
  simp_rw [h]
  rw [prod_ite,weight,show univ.filter (fun j : Fin q => j ∉ S) = univ \ S by ext; simp,
    show univ.filter (fun j : Fin q => j ∈ S) = S by ext; simp]

theorem priced (g : ℕ → ℚ) :
    umean (Fin q → Path) (fun B => if inside x w B then g (hitSet x B).card else 0) =
      totalCost univ (fun j => physicalRate x (bucket x (w j))) g := by
  have e (B : Fin q → Path) : (if inside x w B then g (hitSet x B).card else 0) =
      ∑ S : Finset (Fin q), (if inside x w B ∧ hitSet x B=S then (1:ℚ) else 0)*g S.card := by
    by_cases a : inside x w B <;> simp [a,ite_mul]
  simp_rw [e]
  rw [umean_sum]
  simp_rw [umean_mul_right,maskLaw,totalCost,powerset_univ]

theorem realCount (i : Fin 31) (hi : layer i = 0) (B : Fin (load i) → Path) :
    occupancy i B (dest i x) = (hitSet x B).card := by
  unfold occupancy count Active hitSet
  rw [Fintype.card_subtype]
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  exact activeBit hi x (B j)

#print axioms priced
#print axioms realCount
end
end Short2755.Primary.Trio.Track
