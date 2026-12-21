import Uniform2754IncompleteSideFlagLane
namespace Uniform2754.SideEval.Wide.Four.Spec
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

variable {s : Spec} {b v y i : ℕ}

def unitsAt (s : Spec) (b y : ℕ) :=
  paid s.L y (decode b).1 (decode b).2 s.h 0 s.cap

def coefficient (s : Spec) (b y : ℕ) := s.fixed + 4096*s.unitsAt b y

theorem baseAt (g : s.Valid) (hb : 0 < b) (hi : b ≤ y) (hy : y ≤ s.last)
    (hj : i < 4) :
    s.baseValue b v ((y-b)*4+i) = s.coefficient b y * digit 128 ((y-b)*4+i) v := by
  have last : s.last < 2048 := g.grid.last
  have back : (2*(decode b).2+1)*2^(10-(decode b).1) = b := decodeBack hb (hi.trans_lt (hy.trans_lt last))
  have div : ((y-b)*4+i)/4 = y-b := by omega
  unfold baseValue coefficient unitsAt units
  dsimp only
  rw [div,back,Nat.add_sub_of_le hi]
  ring

def previous (v y b k i : ℕ) :=
  if k ≤ i ∧ free k ((i-k)%4) = true then digit 128 ((y-b)*4+(i-k)) v else 0

theorem priorAt (g : s.Valid) (hb : 0 < b) (hi : b ≤ y) (hy : y ≤ s.last)
    (hj : i < 4) :
    prior (direction b) (s.baseValue b v) ((y-b)*4+i) =
      s.coefficient b y * previous v y b (direction b) i := by
  have h : direction b = 1 ∨ direction b = 2 := by unfold direction; split <;> simp
  unfold prior previous
  by_cases le : direction b ≤ i
  · rw [show (y-b)*4+i-direction b = (y-b)*4+(i-direction b) by omega,
        show ((y-b)*4+(i-direction b))%4 = (i-direction b)%4 by omega]
    simp only [le,show direction b ≤ (y-b)*4+i by omega,true_and]
    split
    · exact baseAt g hb hi hy (by omega)
    simp
  have no : ¬ (direction b ≤ (y-b)*4+i ∧
      free (direction b) (((y-b)*4+i-direction b)%4) = true) := by
    unfold free
    split <;> simp only [decide_eq_true_eq] <;> omega
  rw [if_neg no,if_neg (by simp [le]),mul_zero]

theorem coversPrice (g : s.Valid) (hb : 0 < b) (hi : b ≤ y) (hy : y ≤ s.last)
    (hj : i < 4) (ok : s.batch.fits b v = true) (age : s.age ≤ (decode b).1) :
    2^17 * (s.coefficient b y * digit 128 ((y-b)*4+i) v) +
      s.multiplier b * (s.coefficient b y * previous v y b (direction b) i) ≤
        digit 128 ((y-b)*4+i) (s.cost b v) * 2^40 := by
  rw [componentEq g hj hi hy ok,value,if_neg (not_lt.mpr age),←baseAt g hb hi hy hj,
    ←priorAt g hb hi hy hj]
  exact ceilCharge _ _ _ _

#print axioms coversPrice
end Uniform2754.SideEval.Wide.Four.Spec
