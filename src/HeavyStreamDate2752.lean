import HeavyStreamSeed2752
import HeavyTriangleDate2752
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
namespace RouteDigits
open JointPrice
open _root_.Alias29.FastEnd
variable (L : Book)
open LargePort
variable {n : ℕ} {p : Fin 44}
open _root_.Uniform2752.Heavy.Final
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
  (rowFor)
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.ClosePool.Stream (paid loss run_loss)

def streamBill (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  let r := rowFor k n p.val
  moment (paid (n:=n) r cut) (fun d z => shortRate L p n d z.val)
    (shortTop L p n) (W k n) (loss r cut)

def streamTicks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  ∑ i : Fin 9, ⌈groups (degrees p n) (streamBill L k n p cut) i⌉₊

theorem stream_bound (ok : L.valid) (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (cut d : ℕ) (hi : n ≤ 45) (hd : d ∈ degrees p n) :
    W k n * (∑ z : Cell n, mass k hn p.isLt z.val * price p n d z.val) ≤
      streamBill L k n p cut d := by
  have u (z : Cell n) : price p n d z.val ≤ shortRate L p n d z.val :=
    (rate_le L ok lo hi hd z.property).trans_eq ((short_eq L p z.property d).trans (fast_eq L p hi z.property d)).symm
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun z _ => mul_le_mul_of_nonneg_left (u z) (mass_nn k hn p.isLt z.val))) (W_nonneg k n)) ?_
  let M := fun z : Cell n => mass k hn p.isLt z.val
  let Y := paid (n:=n) (rowFor k n p.val) cut
  let N := fun z => max (Y z) (2^256 * M z)
  have h := price_loss N Y M (fun z => shortRate L p n d z.val)
    (loss (rowFor k n p.val) cut) (shortTop L p n d)
    (fun _ => le_max_right _ _) (fun _ => le_max_left _ _)
    (run_loss k hn p.isLt (by omega) cut) (fun z => (price_nn _ _ _ _).trans (u z))
    (fun z => le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ z.property)))
    (le_max' _ _ (mem_insert_self _ _))
  simp only [streamBill,moment]
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^256)).mpr
  rw [mul_assoc,mul_comm _ ((2:ℚ)^256)]
  exact mul_le_mul_of_nonneg_left h (W_nonneg k n)

theorem streamTicks_bound (ok : L.valid) (hi : n ≤ 45) (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (cut : ℕ) :
    W k n * prob n (deepAt p.val k n) ≤ streamTicks L k n p cut := by
  refine (physical_joint k hn lo).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun d hd => stream_bound L ok k hn lo cut d hi hd)).trans ?_
  rw [← regroup,streamTicks,Nat.cast_sum]
  exact sum_le_sum fun i _ => Nat.le_ceil _

#print axioms stream_bound
#print axioms streamTicks_bound
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
