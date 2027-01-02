import HeavyReplayLoss2752
import HeavyDateReceipt2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace JointPrice
open LargePort
variable {n : ℕ} {p : Fin 44}
open _root_.Uniform2752.Heavy.Final
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
  (rowFor paidCell replayLoss replay_loss)

def topPrice (p : Fin 44) (n d : ℕ) :=
  (insert (0:ℚ) ((cells n).image (price p n d))).max' (by simp)

theorem price_top (p : Fin 44) (n d : ℕ) (z : Cell n) :
    price p n d z.val ≤ topPrice p n d :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ z.property))

theorem top_nn (p : Fin 44) (n d : ℕ) : 0 ≤ topPrice p n d :=
  le_max' _ _ (mem_insert_self _ _)

def degreeBill (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  let r := rowFor k n p.val
  moment (paidCell (n:=n) r cut) (fun d z => price p n d z.val)
    (topPrice p n) (W k n) (replayLoss r cut (p.val+1))

def ticks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  ∑ i : Fin 9, ⌈groups (degrees p n) (degreeBill k n p cut) i⌉₊

theorem degree_bound (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (cut d : ℕ) :
    W k n * (∑ z : Cell n, mass k hn p.isLt z.val * price p n d z.val) ≤
      degreeBill k n p cut d := by
  let M := fun z : Cell n => mass k hn p.isLt z.val
  let Y := paidCell (n:=n) (rowFor k n p.val) cut
  let N := fun z => max (Y z) (2^256 * M z)
  have h := price_loss N Y M (fun z => price p n d z.val)
    (replayLoss (rowFor k n p.val) cut (p.val+1)) (topPrice p n d)
    (fun _ => le_max_right _ _) (fun _ => le_max_left _ _)
    (replay_loss k hn p.isLt (by omega) cut) (fun _ => price_nn _ _ _ _) (price_top _ _ _) (top_nn _ _ _)
  simp only [degreeBill,moment]
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^256)).mpr
  rw [mul_assoc,mul_comm _ ((2:ℚ)^256)]
  exact mul_le_mul_of_nonneg_left h (W_nonneg k n)

theorem ticks_bound (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (cut : ℕ) :
    W k n * prob n (deepAt p.val k n) ≤ ticks k n p cut := by
  refine (physical_joint k hn lo).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun d _ => degree_bound k hn lo cut d)).trans ?_
  rw [← regroup,ticks,Nat.cast_sum]
  exact sum_le_sum fun i _ => Nat.le_ceil _

theorem final_of_finite
    (checks : ∀ k : Fin 3, ∀ u : Fin 17, ∀ t : Fin 8, ∃ cut : ℕ,
      ticks k (u.val+29) ⟨t.val+36,by omega⟩ cut ≤ dateCap k (u.val+29) (t.val+36)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j := by
  apply final_iff.mpr
  intro k u t
  obtain ⟨cut,ht⟩ := checks k u t
  rw [← late_exact _ _ _ (by omega)]
  exact (ticks_bound (p:=⟨t.val+36,by omega⟩) k (by omega : 0 < u.val+29)
    (by dsimp; omega) cut).trans (Nat.cast_le.mpr ht)

#print axioms price_top
#print axioms top_nn
#print axioms degree_bound
#print axioms ticks_bound
#print axioms final_of_finite
end JointPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
