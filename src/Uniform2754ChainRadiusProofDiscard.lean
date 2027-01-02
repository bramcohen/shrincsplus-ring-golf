import Uniform2754ChainRadiusProofMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}
open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r
namespace Sparse
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
def allowance (q : ℕ) (d : Fin 4) (u : ℕ) : Bool :=
 let s := program q d
 empty s.first s.depth 254 (Ordinary2754.Second.need q (Ordinary2754.cap q) (28+d.val+1) 512 - u) 1 &&
 empty s.first s.depth 254 (256-Wave.window q (Ordinary2754.cap q) (36-(28+d.val+1)) 256-q*2-u) 0

def debit (d : Fin 4) (a b : ℕ) : ℕ := (2^(d.val+1)-2)*a + 2^(d.val+1)*b

def clear (q : ℕ) := [0,1,2,3].all fun d : Fin 4 =>
 (List.range (q+1)).all fun a =>
 (List.range (min 4 a+1)).all fun b => allowance q d (debit d a b)

set_option maxHeartbeats 20000000
theorem allSmall : ([3,4,5,6,7,8,9,10].all clear) = true := by decide +kernel

end

def selected (r : Fin n → Choice) := univ.filter fun i => r i ≠ .plain .dark

theorem totalDebit (r : Fin n → Choice) (d : Fin 4) :
    (∑ i, withheld d (r i)) = debit d (selected r).card (mutedSet r).card := by
  unfold debit selected mutedSet
  rw [mul_comm,mul_comm (2^(d.val+1)),←smul_eq_mul,←smul_eq_mul,←sum_const,←sum_const,
      sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases r i with
  | plain p => cases p <;> simp [Choice.run,withheld]
  | muted a l t => fin_cases d <;> simp [withheld]

theorem smallPass (h : 3 ≤ n) (k : n ≤ 10) (r : Fin n → Choice)
    (hm : (mutedSet r).card ≤ 4) (d : Fin 4) :
    allowance n d (∑ i, withheld d (r i)) = true := by
  rw [totalDebit]
  have z := List.all_eq_true.mp allSmall n (by simp;omega)
  have z' := List.all_eq_true.mp z d (by fin_cases d <;> decide)
  have z'' := List.all_eq_true.mp z' (selected r).card
    (List.mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ (selected r))))
  have sub : mutedSet r ⊆ selected r := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun f => ?_⟩
    have neq := (mem_filter.mp hi).2
    rw [f] at neq
    exact neq rfl
  exact List.all_eq_true.mp z'' _ (List.mem_range.mpr
    (Nat.lt_succ_of_le (le_min hm (card_le_card sub))))

theorem discard (u : ℕ) (v : Mask) {x : Summary8}
    (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x)
    (h : 3 ≤ n) (k : n ≤ 10) (hm : (mutedSet r).card ≤ 4)
    (low : stats d g r T (univ \ Cohorts.live T) .shared ≤ x.1 .count + 1) :
    priceRow u d m g r v x = 0 := by
  by_cases sm : x.1 .count < 26
  · have off (j : ℕ) : menuPrice d m g r v x j = 0 := by
      let base := stats d g r T (univ \ Cohorts.live T)
      let c := adjust (radiusAt r) (dataCell d r (base - x.2) j)
      have low' : c.ctx.common ≤ 1 := by
        change base .shared - x.2 .shared ≤ 1
        rw [(Pilot.countShared hx).1]
        exact Nat.sub_le_iff_le_add'.mpr low
      change max 0 (c.bill n d m v (program n d)) = 0
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (smallPass h k r hm d)
      rw [Cell.bill,show c.withheldCount = ∑ i, withheld d (r i) by rfl,runZero _ _ _ _ _ _ _ _ _ 1 low' a b,max_self]
    rw [reachedDot _ _ dom hx sm]
    simp only [off,mul_zero,sum_const_zero]
  exact omitted _ _ _ _ _ (not_lt.mp sm)

#print axioms discard
end Sparse
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
