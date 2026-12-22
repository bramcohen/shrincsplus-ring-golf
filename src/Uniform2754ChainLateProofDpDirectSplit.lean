import Uniform2754ChainPrefixProofMatRow
import Uniform2754ChainLateProofDpDirectGridRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset
set_option maxHeartbeats 1800000

/-- Each output flag has two classes, unmarked and marked. -/
def lane (J : ℕ) (R : Gain) (q : ℕ) : ℕ :=
  let o := decide (2*J ≤ q)
  let t := q / J % 2
  let s := q % J
  if t = 0 then R o 0 s else R o 1 s + R o 2 s

def entry (J : ℕ) (W : Gain) (q : ℕ) : ℕ :=
  W (decide (2*J ≤ q)) (q / J % 2) (q % J)

theorem fourParts (J : ℕ) (f : ℕ → ℕ) :
    (∑ q : Fin (4*J), f q.val) =
      ∑ s ∈ range J, (f s + f (J+s) + f (2*J+s) + f (3*J+s)) := by
  rw [Fin.sum_univ_eq_sum_range, show 4*J = 2*J + 2*J by omega,
      sum_range_add, show 2*J = J+J by omega, sum_range_add, sum_range_add]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [show 3*J+s=J+J+(J+s) by omega]
  omega

theorem laneSum (J : ℕ) (R W : Gain) (same : ∀ o s, s < J → W o 2 s = W o 1 s) :
    (∑ s ∈ range J, ∑ a : Fin 3, ∑ o : Bool, R o a.val s * W o a.val s) =
      ∑ q : Fin (4*J), entry J W q.val * lane J R q.val := by
  rw [fourParts J (fun q => entry J W q * lane J R q)]
  refine sum_congr rfl fun s hs => ?_
  have h := mem_range.mp hs
  have hj : 0 < J := by omega
  have div (a : ℕ) : (a*J+s)/J = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hj, Nat.div_eq_of_lt h, zero_add]
  have rem (a : ℕ) : (a*J+s)%J = s := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  have d := div 1
  have r := rem 1
  rw [one_mul] at d r
  norm_num [Fin.sum_univ_succ,Fintype.sum_bool,entry,lane,
    show ¬ 2*J ≤ s by omega, show ¬ 2*J ≤ J+s by omega,
    show 2*J ≤ 2*J+s by omega, show 2*J ≤ 3*J+s by omega,
    Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, d,r,div 2,rem 2,div 3,rem 3,
    same true s h,same false s h]
  ring

/-- One group may omit successor bounds at zero-rate positions. Only
the chosen split and group must cover the requested continuation. -/
theorem splitGrid {G : ℕ} (A : Deck) (k d : ℕ) (i : Bool) (W : Gain)
    (bits unit : ℕ) (v : Fin G → Fin (4*(k+d+1)) → ℕ)
    (a : Fin (d+1) → Fin (4*(k+d+1)) → ℕ)
    {cap : ℕ} (hv : ∀ g q, v g q ≤ cap)
    (room : cap * (∑ e, ∑ j, a e j) < 2^bits)
    {z : ℕ} (ok : _root_.Uniform2754.DirectKernel.grab bits (4*(k+d+1)) ((d+1)*G)
       (_root_.Uniform2754.DirectKernel.bundle (2^bits) v * _root_.Uniform2754.DirectKernel.gridRates (2^bits) G a) = z)
    (e : Fin (d+1)) (g : Fin G)
    (same : ∀ o s, s < k+d+1 → W o 2 s = W o 1 s)
    (rate : ∀ q : Fin (4*(k+d+1)), lane (k+d+1) (atCell A 28 k e.val (d-e.val) i) q.val = a e q)
    (cover : ∀ q, a e q ≠ 0 → entry (k+d+1) W q.val ≤ v g q * unit) :
    applyPacked A 0 28 k d i W e.val ≤
      _root_.Uniform2754.DirectKernel.slice (bits*(4*(k+d+1))) (e.val*G+g.val) z * unit := by
  rw [applyPacked,_root_.Alias29.PairLite.dotEq _ _ _ _ _ _ e.isLt,
    _root_.Alias29.PairLite.flatten, laneSum _ _ _ same,
    _root_.Uniform2754.DirectKernel.gridRead bits v a hv room ok e g (by omega), sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [rate q]
  by_cases h : a e q = 0
  · simp [h]
  rw [mul_right_comm (v g q)]
  exact Nat.mul_le_mul_right _ (cover q h)

#print axioms splitGrid
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
