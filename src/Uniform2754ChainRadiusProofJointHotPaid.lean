import Uniform2754ChainRadiusProofJointHotSpan
import Uniform2754ChainRadiusProofJointHotLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open MenuDP
open Bands.Cohorts.ChainRim
open _root_.Uniform2754.Small.Packed
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 900000

theorem oneDirect {u s b A p t D k : ℕ} {bit : Bool}
    (lo : 3 ≤ n) (hi : n ≤ 28) (hl : m ∈ Bands.first d)
    (lim : s+b ≤ n) (ha : A ≤ b) (hp : p ≤ b) (ht : t ≤ p)
    (hD : D ≤ b-p) (M : Table n d m s 0 b A) :
    sharedTable n u d m s 0 b A M p t bit D k ≤ numericTable (2^500) n d m s b A p t bit D k := by
  have hu : 0 < (2:ℕ)^500 := by positivity
  refine le_trans ?_ (rowsUpper hu s b A p t lim ha bit D k hD)
  refine (libraryEnvelope MenuDP.actualRaw.expand MenuDP.menuVerified lo hi hl u s b A
    (bandRank (2^500) s) M p t (by omega) ht (fun v y hy j _ => bandRankOk u hu (by omega) hy v j)
    bit (by omega) k).trans ?_
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  have ok : D+(neutral n d s 0 b A p t j).ctx.extra ≤ n := by
    change D+(n-s-p-(b-p)) ≤ n
    omega
  dsimp only [atRank]
  rw [pricedTermEq _ _ _ _ _ _ _ _ ok]

def hotSum (n b s p D A t k : ℕ) (bit : Bool) (d : Fin 4) (l : Mask) (B : ℕ) :=
  ∑ v : Fin 16, 2048^(3*n)*D.factorial *
    limb B (hotPacked n b s p D A t k (if bit then t else t-1) d l v B) (n-(s+p))

def hotTariff (n b s A : ℕ) (d : Fin 4) (l : Mask) (B p t : ℕ) : Channel :=
  fun bit D k =>
    if t+k ≤ A ∧ A+(p-t)+(D-k) ≤ b then
      (hotSum n b s p D A t k bit d l B:ℚ) / common (2^500) n
    else 0

def fitsHot (n b s A : ℕ) (d : Fin 4) (l : Mask) (B : ℕ) :=
  ∀ p ≤ b, ∀ t ≤ p, ∀ bit : Bool, ∀ D ≤ b-p, ∀ k ≤ D,
    t+k ≤ A → A+(p-t)+(D-k) ≤ b →
    ∀ v : Fin 16, hotPacked n b s p D A t k (if bit then t else t-1) d l v 1 < B

theorem hotReceipt {w : Window} {E L u b A s : ℕ} {freq : Code → ℕ}
    (ok : Possible n d w E L freq) (lo : 3 ≤ n) (hi : n ≤ 28)
    (hl : m ∈ Bands.first d) (lim : s+b ≤ n) (ha : A ≤ b)
    (eb : mass freq (fun _ => 1) = b) (ea : mass freq (fun c => c.2.2.2) = A)
    (W : ℕ → ℕ) (S R B : ℕ) (hs : 0 < S) (hr : 0 < R)
    (safe : (∑ i ∈ range (29*b+1), W i)*2^128 ≤ R)
    (fit : fitsHot n b s A d m B)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups freq) (quietGroups freq)
        (hotTariff n b s A d m B) i * S ≤ (W i:ℚ)) :
    histTotal n u d m freq s 0 ≤ (readPrice b W freq R : ℚ) / S := by
  let M := tableDefault n d m s 0 b A
  have small : mass freq (fun _ => 1) ≤ 28 := by omega
  rw [shareTable ok hi u m s 0 b A eb ea lim M]
  refine le_trans (reachableLookup freq small eb ea ?_)
    (transfer b A freq small (hotTariff n b s A d m B) S R hs hr W safe pay)
  intro p hp t ht bit D hd k hk hot cold
  refine (oneDirect lo hi hl lim ha hp ht hd M).trans ?_
  rw [hotTariff,if_pos ⟨hot,cold⟩,numericTable]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hotTable lim ht hk hot cold hi d m bit B (fit p hp t ht bit D hd k hk hot cold)))
    (Nat.cast_nonneg _)
#print axioms hotReceipt
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
