import Uniform2754ChainRadiusProofNull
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

namespace Pilot
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

theorem countShared {freq : Code → ℕ} {cs : List Code} {x : Summary8}
    (hx : Reached freq cs x) :
    x.2 .shared = x.1 .count ∧ (x.1 .count = 0 → x=0) := by
  induction hx with
  | zero => simp
  | @add cs c x k ok tail ih =>
    constructor
    · simp [feature,ih.1]
    · intro h
      have e : k + x.1 .count = 0 := by simpa [feature] using h
      rw [show k=0 by omega,ih.2 (by omega),zero_smul,zero_add]

theorem otherZero (u : ℕ) (v : Mask) {x : Summary8}
    (hx : Reached (tenFrequency 0 startG choiceR) ten x) (ne : x ≠ 0) :
    priceRow u 0 {0} startG choiceR v x = 0 := by
  have sz : baseStats .shared = 2 := by decide +kernel
  have pos : 0 < x.2 .shared := by
    rw [(countShared hx).1]
    exact Nat.pos_of_ne_zero (fun h => ne ((countShared hx).2 h))
  by_cases sm : x.1 .count < 26
  · have off (j : ℕ) : menuPrice 0 {0} startG choiceR v x j = 0 := by
      let c := adjust (radiusAt choiceR) (dataCell 0 choiceR (baseStats - x.2) j)
      have wh : c.withheldCount = 0 := by
        change (∑ i,withheld 0 (choiceR i)) = 0
        refine sum_eq_zero fun i _ => ?_
        fin_cases i <;> rfl
      have low : c.ctx.common ≤ 1 := by
        change baseStats .shared - x.2 .shared ≤ 1
        omega
      change max 0 (c.bill 3 0 {0} v (program 3 0)) = 0
      rw [Cell.bill,wh,Sparse.zero3 _ _ _ _ _ low,max_self]
    rw [reachedDot _ _ dom hx sm]
    simp only [off,mul_zero,sum_const_zero]
  exact omitted _ _ _ _ _ (not_lt.mp sm)

def firstTicks (x : Summary8) : ℕ :=
  if x.1 .count = 0 then 888206340657799846635310695105728636 else 0

theorem payMask (u : ℕ) {x : Summary8}
    (hx : Reached (tenFrequency 0 startG choiceR) ten x) :
    priceRow u 0 {0} startG choiceR ∅ x * 2^180 ≤ (firstTicks x : ℚ) := by
  by_cases eq : x.1 .count = 0
  · have zero := (countShared hx).2 eq
    subst x
    rw [firstTicks,if_pos eq]
    exact_mod_cast payFirst u
  rw [otherZero u ∅ hx (fun z => eq (by rw [z];rfl)),zero_mul]
  positivity


theorem codesSupported (freq : Code → ℕ) (cs : List Code) (z : ℕ) :
    codesBill freq cs (fun x => if x.1 .count=0 then z else 0) = z := by
  have gone (bs : List Code) : codesBill freq bs (fun _ => 0) = 0 := by
    induction bs with
    | nil => rfl
    | cons c bs ih => simp [codesBill,ih]
  induction cs with
  | nil => simp [codesBill]
  | cons c cs ih =>
    rw [codesBill,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simpa using ih
    intro k _ hk
    have off : (fun x : Summary8 =>
        if (k • (feature c,feature c) + x).1 .count = 0 then z else 0) = fun _ => 0 := by
      funext x
      simp [feature,hk]
    rw [off,gone,mul_zero,mul_zero]

theorem pilotSum (u : ℕ) :
    binSum (catalogue (tenFrequency 0 startG choiceR))
        (priceRow u 0 {0} startG choiceR ∅) * 2^180 ≤
      (888206340657799846635310695105728636:ℚ) := by
  have bound := forward (tenFrequency 0 startG choiceR) ten (2^180)
    (priceRow u 0 {0} startG choiceR ∅) firstTicks (by
      intro x h
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using payMask u h)
  unfold firstTicks at bound
  rw [codesSupported] at bound
  simpa only [Nat.cast_pow,Nat.cast_ofNat,catalogue] using bound

#print axioms pilotSum
end Pilot
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
