import HeavyEarlySeed2752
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
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.ClosePool.Early (paid loss run_loss)

def earlyBill (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  let r := rowFor k n p.val
  moment (paid (n:=n) r cut) (fun d z => shortRate L p n d z.val)
    (shortTop L p n) (W k n) (loss r cut)

def earlyTicks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  ∑ i : Fin 9, ⌈groups (degrees p n) (earlyBill L k n p cut) i⌉₊

theorem early_bound (ok : L.valid) (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (cut d : ℕ) (hi : n ≤ 45) (hd : d ∈ degrees p n) :
    W k n * (∑ z : Cell n, mass k hn p.isLt z.val * price p n d z.val) ≤
      earlyBill L k n p cut d := by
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
  simp only [earlyBill,moment]
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^256)).mpr
  rw [mul_assoc,mul_comm _ ((2:ℚ)^256)]
  exact mul_le_mul_of_nonneg_left h (W_nonneg k n)

theorem earlyTicks_bound (ok : L.valid) (hi : n ≤ 45) (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) (cut : ℕ) :
    W k n * prob n (deepAt p.val k n) ≤ earlyTicks L k n p cut := by
  refine (physical_joint k hn lo).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun d hd => early_bound L ok k hn lo cut d hi hd)).trans ?_
  rw [← regroup,earlyTicks,Nat.cast_sum]
  exact sum_le_sum fun i _ => Nat.le_ceil _

#print axioms early_bound
#print axioms earlyTicks_bound

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

open Contacts Batch Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open JointPrice LargePort
open _root_.Uniform2752.Heavy.Final
open _root_.Alias29.FastEnd
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix (rowFor jointKey)
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.ClosePool.Early (result result_eq)

set_option maxRecDepth 16000


def pairedTicks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  let a := result k n cut p.val
  let census := CensusIndex.index (rowFor k n p.val) a.1
  let Y := fun z : Cell n => (CensusIndex.read census (jointKey z) : ℚ)
  let due := moment Y (fun d z => shortRate L p n d z.val) (shortTop L p n) (W k n) a.2
  ∑ i : Fin 9, ⌈groups (degrees p n) due i⌉₊

theorem paired_eq (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) (lo : 36 ≤ p.val) :
    pairedTicks L k n p cut = earlyTicks L k n p cut := by
  unfold pairedTicks
  rw [result_eq k n cut lo p.isLt]
  rfl

theorem final_of_paired (ok : L.valid)
    (checks : ∀ k : Fin 3, ∀ u : Fin 17, ∃ cut : ℕ, ∀ t : Fin 8,
      pairedTicks L k (u.val+29) ⟨t.val+36,by omega⟩ cut ≤ dateCap k (u.val+29) (t.val+36)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j := by
  apply final_iff.mpr
  intro k u t
  obtain ⟨cut,h⟩ := checks k u
  have ht := h t
  rw [paired_eq L k (u.val+29) ⟨t.val+36,by omega⟩ cut (by dsimp; omega)] at ht
  rw [← late_exact _ _ _ (by omega)]
  exact (earlyTicks_bound (p:=⟨t.val+36,by omega⟩) L ok (by omega : u.val+29 ≤ 45) k
    (by omega : 0 < u.val+29) (by dsimp; omega) cut).trans (Nat.cast_le.mpr ht)

#print axioms paired_eq
#print axioms final_of_paired
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
