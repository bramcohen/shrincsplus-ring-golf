import Uniform2754LightTicketPrice

/-! UNTESTED. Factor the seven prefix bills by (k,x), so each check
needs only the remaining two counts and their tag combinations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2400000

def prefixTile (q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (fee : Window → ℕ) (k x : ℕ) :=
  sumTo (fun y => sumTo (fun z =>
    sumTo (fun a => sumTo (fun b => sumTo (fun t =>
      let w : Window := ⟨k,x,y,z,a,b,t⟩
      let n := ordinary w + wild k
      if n == 0 then 0 else n * fee w)
      (if z == 0 then 1 else 2)) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2))
    (q+1-k-x-y)) (q+1-k-x)

def tileTotal (q : ℕ) (v : ℕ → ℕ → ℕ) :=
  sumTo (fun k => sumTo (v k) (q+1-k)) (q+1)

theorem prefixAmount_le_tiles (q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (fee : Window → ℕ) (v : ℕ → ℕ → ℕ)
    (tiles : ∀ k ≤ q, ∀ x ≤ q-k, prefixTile q ordinary wild fee k x ≤ v k x) :
    prefixAmount q ordinary wild fee ≤ tileTotal q v := by
  change tileTotal q (prefixTile q ordinary wild fee) ≤ _
  unfold tileTotal
  rw [lightSumTo_eq, lightSumTo_eq]
  refine sum_le_sum fun k hk => ?_
  rw [lightSumTo_eq, lightSumTo_eq]
  refine sum_le_sum fun x hx => ?_
  rw [mem_range] at hk hx
  exact tiles k (by omega) x (by omega)

open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse

theorem ticketCharge_of_tiles (u q : ℕ) (L : Window → ℕ) (p : ℕ → Menu)
    (x : ℕ → ℕ × ℕ) (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ)
    (a : ℕ) (ha : a < 7) (v : ℕ → ℕ → ℕ)
    (tiles : ∀ k ≤ q, ∀ j ≤ q-k, prefixTile q (ordinary (6-a)) (wild (6-a))
      (if a = 0 then L else ticketPrice u (7-a) q (p (a-1))) k j ≤ v k j)
    (total : tileTotal q v * (x a).2 ≤ (x a).1 *
      (if a = 0 then 2^(192+144) else 2^192 * advanceUnit u (7-a) q (H q))) :
    ticketCharge u q L p x ordinary wild a = true := by
  by_cases h : a = 0
  · subst a
    rw [if_pos rfl] at total
    rw [ticketCharge, if_pos rfl, decide_eq_true_eq]
    exact (Nat.mul_le_mul_right _ (prefixAmount_le_tiles q (ordinary 6) (wild 6) L v tiles)).trans total
  · simp only [if_neg h, show 6-a = 7-a-1 by omega] at tiles total
    rw [ticketCharge, if_neg h, if_neg (show a ≠ 7 by omega), decide_eq_true_eq]
    exact (Nat.mul_le_mul_right _ (prefixAmount_le_tiles q _ _ _ v tiles)).trans total

#print axioms prefixAmount_le_tiles
#print axioms ticketCharge_of_tiles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
