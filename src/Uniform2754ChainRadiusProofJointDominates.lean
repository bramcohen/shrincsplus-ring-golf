import Uniform2754ChainRimDominates
import Uniform2754ChainRadiusProofJointMixed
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
open Polynomial

theorem productAbs {x y X Y : ℚ[X]} {q : ℕ} (a : Dominates q x X) (b : Dominates q y Y)
    {i : ℕ} (hi : i ≤ (q+1)*q+q) : |(x*y).coeff i| ≤ (X*Y).coeff i := by
  rw [coeff_mul,coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have hm := HasAntidiagonal.mem_antidiagonal.mp hj
  rw [abs_mul]
  exact mul_le_mul (a _ (by omega)) (b _ (by omega)) (abs_nonneg _)
    ((abs_nonneg _).trans (a _ (by omega)))

theorem termAbs (ctx : Context) {q D : ℕ} (hD : D ≤ q) (k : ℕ)
    {x X : EarlyTables} {y Y : LateTables}
    (hx : ∀ b r, r ≤ q → Dominates q (x b r) (X b r))
    (hy : ∀ b s, s ≤ ctx.extra → ∀ r, r ≤ q → Dominates q (y b s r) (Y b s r)) :
    |term ctx q x y D k| ≤ term ctx q X Y D k := by
  unfold term
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  simp only [mem_range] at hs hr hj
  have h := Nat.mul_le_mul_left (q+1) hD
  rw [abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ChainRim.sleepingNN ..))]
  exact mul_le_mul_of_nonneg_right (productAbs (hx b r (by omega)) (hy b s (by omega) r (by omega))
    (by omega)) (mul_nonneg (Nat.cast_nonneg _) (ChainRim.sleepingNN ..))

theorem regular (W : Library) (ready : W.Ready) (lo : 3 ≤ n) (hi : n ≤ 28)
    {l : Mask} (hl : l ∈ Bands.first d) (s b A p t j : ℕ) (v : Mask)
    (c : Certificate (neutral n d s 0 b A p t j) n d l v (program n d))
    {D : ℕ} (hD : D ≤ n) (k : ℕ) :
    let z := neutral n d s 0 b A p t j
    |term z.ctx n c.left c.right D k| ≤
      term z.ctx n (W.P n d (n-b) l) (W.T n d z.limit v) D k := by
  intro z
  have cap : z.limit ≤ n := by
    change (if n-(n-s-p) ≤ 5 then n-(n-s-p) else min n (blockLimit (n-(n-s-p)))) ≤ n
    split <;> omega
  have ex : z.ctx.extra ≤ n := by
    change n-s-p-(b-p) ≤ n
    omega
  refine termAbs z.ctx hD k ?_ ?_
  · intro B r hr i hi'
    rw [c.lead B r i]
    have wh : (neutral n d s 0 b A p t j).withheldCount = (n-b)*(2^(d.val+1)-2) := by
      simp [neutral,adjust,compressed]
    have db : (neutral n d s 0 b A p t j).debits =
        fun i => Wide.demand n (Ordinary2754.cap n) 28 i 8 - n*(2^(i.val+1)-2) := by
      simp [neutral,adjust,compressed]
    rw [wh,db]
    exact ready.front n lo hi d (n-b) (by omega) l hl B r hr i hi'
  intro B a ha r hr i hi'
  rw [c.tail B a r i]
  have same : latePart (neutral n d s 0 b A p t j).ctx B n a r =
      latePart (PackedRow.shell n) B n a r := by
    funext V
    cases V <;> rfl
  rw [same]
  exact ready.rear n lo hi d z.limit cap v B a (ha.trans ex) r hr i hi'

#print axioms regular
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
