import Uniform2754LightTicketBill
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

open _root_.Uniform2754.LightRecordCeiling

private theorem bill_le_of_numerator (A : TicketInputs) (t : Fin 28) (b i n cap : ℕ)
    (bound : (A.ratio t b i).1 ≤ n)
    (ok : rowOk (n, (A.ratio t b i).2) (billWeight t i) (stagePair b) cap = true) :
    (A.bill t b i).2 ≤ cap := by
  apply A.bill_le_of_rowOk
  simp only [rowOk, decide_eq_true_eq] at ok ⊢
  exact ⟨ok.1, (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ bound))).trans ok.2⟩

/-- The unit check reads the small tile totals and the denominator.
The full prefix numerator is only used symbolically. -/
theorem TicketInputs.bill_le_of_tiles (A : TicketInputs) (t : Fin 28) (i : Fin 3)
    (b : ℕ) (hb : 0 < b) (v : ℕ → ℕ → ℕ) (cap : ℕ)
    (tiles : ∀ k ≤ t.val+1, ∀ j ≤ t.val+1-k,
      prefixTile (t.val+1) (A.ordinary i (b-1)) (A.wild i (b-1))
        (if b = 7 then A.first else
          ticketPrice (Event.width i) b (t.val+1) (A.menus i (6-b))) k j ≤ v k j)
    (ok : rowOk (tileTotal (t.val+1) v, (A.ratio t b i.val).2)
      (billWeight t i.val) (stagePair b) cap = true) :
    (A.bill t b i.val).2 ≤ cap := by
  have bound : (A.ratio t b i.val).1 ≤ tileTotal (t.val+1) v := by
    rw [TicketInputs.ratio, dif_pos i.isLt]
    by_cases h : b = 7
    · subst b
      simp only [if_pos rfl, ↓reduceIte] at tiles
      exact prefixAmount_le_tiles (t.val+1) (A.ordinary i 6) (A.wild i 6) A.first v tiles
    · simp only [if_neg h] at tiles
      simp only [ticketRatio, if_neg h, if_neg (Nat.ne_of_gt hb)]
      exact prefixAmount_le_tiles (t.val+1) _ _ _ v tiles
  exact bill_le_of_numerator A t b i.val _ cap bound ok

def rootTotal (u q : ℕ) (v : ℕ → ℕ) :=
  sumTo (fun l => q.choose l * ((u-1)^(q-l) * v l)) (q+1)

/-- At stage zero each origin can be priced separately. -/
theorem TicketInputs.bill_le_of_origins (A : TicketInputs) (t : Fin 28) (i : Fin 3)
    (v : ℕ → ℕ) (cap : ℕ)
    (prices : ∀ l ≤ t.val+1, ticketPrice (Event.width i) 0 (t.val+1) (A.menus i 6)
      (Paired.Duty.start (Reuse.origin l)) ≤ v l)
    (ok : rowOk (rootTotal (Event.width i) (t.val+1) v, (A.ratio t 0 i.val).2)
      (billWeight t i.val) (stagePair 0) cap = true) :
    (A.bill t 0 i.val).2 ≤ cap := by
  refine bill_le_of_numerator A t 0 i.val _ cap ?_ ok
  rw [TicketInputs.ratio, dif_pos i.isLt]
  change ticketRoot (Event.width i) (t.val+1) (A.menus i 6) ≤ _
  simp only [ticketRoot, rootTotal, lightSumTo_eq]
  refine sum_le_sum fun l hl => ?_
  rw [mem_range] at hl
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (prices l (by omega)))

#print axioms TicketInputs.bill_le_of_origins
#print axioms TicketInputs.bill_le_of_tiles
#print axioms prefixAmount_le_tiles
#print axioms ticketCharge_of_tiles
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
