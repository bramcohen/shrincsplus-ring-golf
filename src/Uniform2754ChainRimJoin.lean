import Uniform2754ChainRimCross
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000

theorem maskedScale (q N : ℕ) (K : ℕ → ℕ → ℚ) (w : ℚ) (p : ℚ[X]) :
    maskedCost q N K (C w * p) = w * maskedCost q N K p := by
  simp only [maskedCost,coeff_C_mul,mul_sum,mul_assoc]

def leftLane (q d r : ℕ) (w : ℚ) (A : ℕ → ℚ) : ℚ[X] :=
  if r ≤ d then C w * firstTable q d r A else 0

def rightLane (q e s r : ℕ) (v : ℚ) (Y : ℕ → ℕ → ℚ) : ℚ[X] :=
  if s+r ≤ e then C v * secondTable q e s r (Y s) else 0

theorem laneProduct (q d e N R n H c : ℕ) (cs : List Assignment.Block) (A : ℕ → ℚ)
    (Y : ℕ → ℕ → ℚ) (w v : ℚ) (lim : N+R ≤ q) (hd : d ≤ q) :
    w * (v * evaluate d e N R n H c cs A Y) =
      ∑ s ∈ range (R+1), ∑ r ∈ range (q+1),maskedCost q N (kernelCost s R n H c cs)
        (leftLane q d r w A * rightLane q e s r v Y) := by
  rw [pooled q d e N R n H c cs A Y lim]
  simp only [mul_sum]
  let F := fun s => ∑ r ∈ range (q+1),maskedCost q N (kernelCost s R n H c cs)
        (leftLane q d r w A * rightLane q e s r v Y)
  have hF : ∑ s ∈ range (R+1), F s = ∑ s ∈ range (e+1), if s ≤ R then F s else 0 := by
    rw [← sum_filter]
    symm
    apply sum_subset
    · intro s hs
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
    intro s hs h
    have he' : e<s := by simp at h hs; omega
    unfold F
    apply sum_eq_zero
    intro r _
    simp [rightLane,show ¬s+r ≤ e by omega,maskedCost]
  rw [hF]
  apply sum_congr rfl
  intro s hs
  by_cases hR' : s≤R
  case neg => simp [hR']
  rw [if_pos hR']
  unfold F
  have es := mem_range.mp hs
  rw [←sum_subset (range_mono (Nat.succ_le_succ hd)) (f := fun r =>
    maskedCost q N (kernelCost s R n H c cs) (leftLane q d r w A * rightLane q e s r v Y))
    (by intro r _ nr; simp [leftLane,show ¬r≤d by simpa using nr,maskedCost])]
  apply sum_congr rfl
  intro r hr
  have rd : r ≤ d := by simpa using hr
  by_cases z : r ≤ e-s
  · simp only [if_pos (And.intro hR' z),leftLane,rightLane,if_pos rd,
      if_pos (show s+r ≤ e by omega)]
    rw [mul_mul_mul_comm,←map_mul,maskedScale,mul_assoc]
  simp [z,rightLane,show ¬s+r ≤ e by omega,maskedCost]

theorem joined {U V : Type} (I : Finset U) (J : Finset V)
    (q N R n H c : ℕ) (cs : List Assignment.Block) (lim : N+R ≤ q)
    (d : U → ℕ) (e : V → ℕ) (w : U → ℚ) (v : V → ℚ)
    (A : U → ℕ → ℚ) (Y : V → ℕ → ℕ → ℚ)
    (hd : ∀ i ∈ I,d i ≤ q) :
    (∑ i ∈ I, ∑ j ∈ J,w i * (v j * evaluate (d i) (e j) N R n H c cs (A i) (Y j))) =
      ∑ s ∈ range (R+1), ∑ r ∈ range (q+1),maskedCost q N (kernelCost s R n H c cs)
        ((∑ i ∈ I,leftLane q (d i) r (w i) (A i)) *
         (∑ j ∈ J,rightLane q (e j) s r (v j) (Y j))) := by
  simp only [sum_mul,maskedSum]
  simp only [mul_sum,maskedSum]
  simp_rw [sum_comm (s := range (q+1)) (t := I)]
  rw [sum_comm (s := range (R+1))]
  apply sum_congr rfl
  intro i hi
  simp_rw [sum_comm (s := range (q+1)) (t := J)]
  rw [sum_comm (s := range (R+1))]
  apply sum_congr rfl
  intro j hj
  exact laneProduct q _ _ _ _ _ _ _ cs _ _ _ _ lim (hd i hi)

