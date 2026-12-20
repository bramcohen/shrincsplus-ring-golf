import Uniform2754ChainRepairGapPoolGrid

/-! The exact product behind the fixed-point base charge. Group each generation
into two endpoints and the remaining full-weight slots. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section

theorem spanProduct (u : ℤ) (hu : 0 < u) (a b : ℚ) :
    (∏ y ∈ Icc (0 : ℤ) u, if y = 0 ∨ y = u then b else a) =
      a^(u.toNat-1) * b^2 := by
  have eq : Icc (0 : ℤ) u = insert 0 (insert u (Ioo 0 u)) := by
    ext y
    simp only [mem_Icc,mem_insert,mem_Ioo]
    omega
  rw [eq,prod_insert (by simp [hu.ne]),prod_insert (by simp)]
  have inner : (∏ y ∈ Ioo (0 : ℤ) u, if y = 0 ∨ y = u then b else a) = a^(u.toNat-1) := by
    rw [prod_congr rfl (g := fun _ => a) (fun y hy => by
      have := mem_Ioo.mp hy
      rw [if_neg (by omega)]),prod_const]
    congr 1
    rw [Int.card_Ioo]
    omega
  rw [inner,if_pos (Or.inl rfl),if_pos (Or.inr rfl),pow_two,← mul_assoc,mul_comm]

def baseFactor (D o x : ℚ) (V : ℕ → ℚ) (a i m : ℕ) : ℚ :=
  1 + o*((D^(m*(size (a-i-1)).toNat)-1)*(1+x*V i))

theorem gridBase_eq (g : ℤ) (hg : 0 < g) (a : ℕ) (D o x : ℚ) (V : ℕ → ℚ) :
    gridBase g a D o x V =
      ∏ i ∈ range a, baseFactor D o x V a i 2 ^ ((g*size i).toNat-1) *
        baseFactor D o x V a i 1 ^ 2 := by
  unfold gridBase Extra.base slotsHere
  rw [prod_biUnion]
  · refine prod_congr rfl fun i _ => ?_
    rw [prod_image]
    · have hp : 0 < g*size i := Int.mul_pos hg (Int.pow_pos (by decide))
      refine Eq.trans ?_ (spanProduct _ hp _ _)
      refine prod_congr rfl fun y _ => ?_
      simp only [Grouped.supplement,delta,slotWeight,baseFactor]
      split <;> rfl
    · intro x _ y _ eq
      exact (Prod.mk.inj eq).2
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,eq⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj eq).1.symm

#print axioms spanProduct
#print axioms gridBase_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
