import RetainShiftSum2752
import RetainAdjoint2752
import RetainFeeNumeratorProof2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Reuse.Later.Walk2752.Source2752.Terminal (asleep_eq)
open RetainPacked2752 (descend)

theorem rear_shift (on : ℕ) (P T : Prices) (v n k x : ℕ) (h : k ≤ n) :
    sleepy (rear on P T v) n k x =
      ∑ j ∈ range (on+1), P v j * 2048^j *
        sleepy (T j) (n+(on-j)) (k+(on-j)) x := by
  have eq : rear on P T v = fun y => ∑ j ∈ range (on+1),
      P v j * 2048^j * sleepy (T j) (on-j) (on-j) y := by
    funext y
    simp only [rear, add_eq, asleep_eq]
  rw [eq, sum_fixed (on+1) (fun j => P v j * 2048^j)
    (fun j => sleepy (T j) (on-j) (on-j))]
  exact sum_congr rfl fun j _ => congrArg (P v j * 2048^j * ·)
    (compose_hot (T j) n k (on-j) x h)

def panel (D a on : ℕ) (B : Tickets) (P T : Prices) (v i x : ℕ) :=
  ∑ y ∈ range (D+i+1), B v i y *
    sleepy (rear on P T v) (a-i) (a-i) (x+y)

theorem panel_shift (D a on : ℕ) (B : Tickets) (P T : Prices) (v i L z : ℕ) (hz : z ≤ L) :
    sleepy (panel D a on B P T v i) L z 0 =
      ∑ y ∈ range (D+i+1), B v i y *
        ∑ j ∈ range (on+1), P v j * 2048^j *
          sleepy (T j) (L+(a-i)+(on-j)) (z+(a-i)+(on-j)) y := by
  unfold panel
  rw [sum_shift (D+i+1) (B v i) (fun y => y)
    (fun _ => sleepy (rear on P T v) (a-i) (a-i))]
  apply sum_congr rfl
  intro y _
  rw [zero_add, compose_hot _ _ _ _ _ hz, rear_shift _ _ _ _ _ _ _ (by omega)]

def maskDot (D a on : ℕ) (B : Tickets) (P T : Prices) (v x : ℕ) :=
  ∑ i ∈ range (a+1), descend a i * panel D a on B P T v i x

theorem tariffNum_eq (D a on L masks : ℕ) (B : Tickets) (P T : Prices)
    (z : ℕ) (hz : z ≤ L) :
    tariffNum D a on L masks B P T z =
      ∑ v ∈ range masks, ∑ i ∈ range (a+1), descend a i *
        ∑ y ∈ range (D+i+1), B v i y *
          ∑ j ∈ range (on+1), P v j * 2048^j *
            sleepy (T j) (L+(a-i)+(on-j)) (z+(a-i)+(on-j)) y := by
  rw [tariffNum, dots_eq _ _ _ hz]
  have eq (x : ℕ) (_ : 0 ≤ x) (hx : x ≤ 0+L) :
      RetainPacked2752.Products.column D a on L masks B P T x =
        ∑ v ∈ range masks, maskDot D a on B P T v x := by
    rw [RetainPacked2752.Products.column, add_eq]
    apply sum_congr rfl
    intro v _
    rw [corr_eq _ _ _ _ _ (by omega), front_dot]
    <;> rfl
  rw [local_shift _ (fun x => ∑ v ∈ range masks, maskDot D a on B P T v x) L z 0 eq,
    sum_plain masks (maskDot D a on B P T)]
  apply sum_congr rfl
  intro v _
  unfold maskDot
  rw [sum_fixed (a+1) (descend a) (panel D a on B P T v)]
  apply sum_congr rfl
  intro i _
  rw [panel_shift _ _ _ _ _ _ _ _ _ _ hz]

theorem shift_counts (q D a on L z i j : ℕ)
    (load : L + D + a + on = q) (hz : z ≤ L) (hi : i ≤ a) (hj : j ≤ on) :
    let h := a+on+z
    let k := h-j-i
    let n := max (q-j-(D+i)) k
    n = L+(a-i)+(on-j) ∧ k = z+(a-i)+(on-j) ∧
      4*q-(D+i+n) = 3*q+j := by
  dsimp only
  omega

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
