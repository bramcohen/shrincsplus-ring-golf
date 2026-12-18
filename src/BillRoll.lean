import Roll
import WrapProduct
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll

def truncated (x : Phys) (v : Path) (limit : ℕ) :=
  pattern x (cutStart x v) (strip v (liftPath x) limit)
def startMass (x : Phys) (v : Path) : ℚ :=
  if cutStart x v then 1/16 else 15/16

theorem sameFlag (x : Phys) (v : Path) : cutStart x v = true ↔ sameAt v (liftPath x) := by
  unfold sameAt cutStart
  rw [decide_eq_true_eq]
  change _ ↔ v.1.val%16=(x.1.val+16*0)%16
  omega

theorem exactProfile (x : Phys) (v : Path) (limit : ℕ) :
    mass (truncated x v limit) = startMass x v * rawCost (fresh v (liftPath x) none)
      (scan (strip v (liftPath x) limit) 0 0 44).marks := by
  unfold Joint.mass truncated pattern startMass
  simp only
  by_cases a : cutStart x v = true
  · rw [if_pos a,if_pos a,allOrdinary _ (fun h => h.2 ((sameFlag _ _).mp a))]
    ring
  · rw [if_neg a,if_neg a]
    have hf : fresh v (liftPath x) none := ⟨rfl,fun u => a ((sameFlag _ _).mpr u)⟩
    cases (scan (strip v (liftPath x) limit) 0 0 44).marks <;> simp [rawCost,hf]

def rolled (x : Phys) (v : Path) (limit : ℕ) :=
  startMass x v * roll v (liftPath x) limit none 0 44

theorem fullyPaid (x : Phys) (v : Path) (limit : ℕ) :
    mass (truncated x v limit) ≤ rolled x v limit := by
  rw [exactProfile,rolled]
  apply mul_le_mul_of_nonneg_left _ (by unfold startMass; split <;> norm_num)
  have z := rollBound v (liftPath x) limit 44 0 0 none (by decide) (fun _ => ⟨rfl,fun _ _ => by omega⟩)
  rwa [prepaid,one_mul] at z

theorem headPaid (x : Phys) (v : Path) :
    mass (headPattern x v) ≤ rolled x v 42 := fullyPaid x v 42

theorem wrapPaid (x : Phys) (i : Fin 31) (hi : layer i = 0)
    (se : seam x=0 ∨ seam x=2047 ∨ seam x=2048)
    (v : Fin (load i) → Path) (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    umean (Fin (load i) → Path) (fun B => if inside x v B then g (occupancy i B (dest i x)) else 0) ≤
      (∏ j, rolled x (v j) 42) *
        totalCost univ (fun j => bern (occupancyRate (timeLeft x (atSeam x se) (v j)))) g := by
  apply (physicalWrap x i hi (atSeam x se) v g nn inc).trans
  apply mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => massNN _) (fun _ _ => headPaid _ _))
  apply sum_nonneg
  intro u _
  apply mul_nonneg _ (nn _)
  apply mul_nonneg
  · apply prod_nonneg
    intro j _
    simp only [bern]
    unfold occupancyRate
    split_ifs <;> norm_num
  · apply prod_nonneg
    intro j _
    simp only [bern]
    unfold occupancyRate
    split_ifs <;> norm_num

#print axioms fullyPaid
#print axioms wrapPaid
end
end Short2755.Primary.Trio.Track
