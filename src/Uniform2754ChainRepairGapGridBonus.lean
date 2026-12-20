import Uniform2754ChainRepairGapFollow
import Uniform2754ChainRepairGapGridCounts
import Uniform2754ChainRepairGapPoolGrid

/-! Evaluate the slot bonus of one tile using two counts per generation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 1000000

def premium (D o x v : ℚ) (a i m : ℕ) :=
  let t := (D^(m*(size (a-i-1)).toNat)-1)*(1+x*v)
  t / (1+o*t)

def generationBonus (g : ℤ) (a : ℕ) (D o x : ℚ) (V : ℕ → ℚ) (y z : ℤ) (j i : ℕ) :=
  let n := g*size i
  let b := arcStart y z j i
  let l := arcLength j i
  ((insideCount n b l : ℚ) * premium D o x (V i) a i 2 +
    (endCount n b l : ℚ) * premium D o x (V i) a i 1) / ((min 2048 l : ℤ) : ℚ)

theorem gridBonus_eq (g : ℤ) (a : ℕ) (hg : 0 < g) (space : g*size a ≤ 1024)
    (D o x : ℚ) (V : ℕ → ℚ) (y z : ℤ) {j : ℕ} (hj : j ≤ 10) :
    Extra.bonus o (Grouped.supplement ⟨a,g,0,[]⟩ D x V)
        (SheetMass.slotRate y) (slotsHere g a) (j,z) =
      1 + ∑ i ∈ range a, generationBonus g a D o x V y z j i := by
  unfold Extra.bonus slotsHere
  rw [sum_biUnion]
  · congr 1
    apply sum_congr rfl
    intro i hi
    rw [sum_image]
    · have hn : 0 < g*size i := Int.mul_pos hg (size_pos i)
      have un : g*size i ≤ 1024 :=
        (Int.mul_le_mul_of_nonneg_left (size_mono (mem_range.mp hi).le) hg.le).trans space
      have hx : 0 ≤ arcStart y z j i := Int.emod_nonneg _ (by decide : (2049:ℤ) ≠ 0)
      have ux : arcStart y z j i < 2049 := Int.emod_lt_of_pos _ (by decide : (0:ℤ) < 2049)
      have hl : 0 < arcLength j i := Int.mul_pos (Int.mul_pos (by decide) (size_pos _)) (size_pos _)
      dsimp only [generationBonus]
      rw [← hitSum hn un hx ux hl,div_eq_mul_inv,sum_mul]
      refine sum_congr rfl fun u _ => ?_
      simp only [SheetMass.slotRate,followingArc y z hj,Grouped.supplement,delta,slotWeight,premium]
      split_ifs <;> ring
    · intro u _ v _ eq
      exact (Prod.mk.inj eq).2
  · intro i _ k _ ne
    apply disjoint_left.mpr
    intro w hi hk
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,eq⟩ := mem_image.mp hk
    exact ne (Prod.mk.inj eq).1.symm

#print axioms gridBonus_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
