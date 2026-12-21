import Uniform2754ChainLateProofDpPrice

/-! Choose the least daily charge over the legal rebates, before observing ranks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}

variable (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j) (t : ℕ)

def optionsAt :=
  univ.filter fun S : Finset (Fin n) => S.card ≤ 1 ∧ ∀ i ∈ S, mayWaive k x y z i t

def optionPrice (S : Finset (Fin n)) :=
  ∏ i, datedFee k x y z (fun q _ => q ∈ S) t i

theorem cheapest_exists :
    ∃ S ∈ optionsAt k x y z t, ∀ T ∈ optionsAt k x y z t,
      optionPrice k x y z t S ≤ optionPrice k x y z t T := by
  apply exists_min_image
  exact ⟨∅, by simp [optionsAt]⟩

def cheapest := (cheapest_exists k x y z t).choose

theorem cheapest_mem : cheapest k x y z t ∈ optionsAt k x y z t :=
  (cheapest_exists k x y z t).choose_spec.1

def daily := optionPrice k x y z t (cheapest k x y z t)

theorem daily_nonneg : 0 ≤ daily k x y z t := by
  unfold daily optionPrice
  apply prod_nonneg
  intro i _
  unfold datedFee rawFactor
  split_ifs <;> norm_num

theorem daily_full : daily k x y z t ≤
    ∏ i, if seen z i (t+1) then rawFactor k x (y i) j (t+1) else 1 := by
  have h := (cheapest_exists k x y z t).choose_spec.2 ∅ (by simp [optionsAt])
  refine le_trans h (le_of_eq ?_)
  unfold optionPrice
  apply prod_congr rfl
  intro i _
  by_cases hi : seen z i (t+1) <;> simp [datedFee,hi]

theorem daily_skip {i : Fin n} (h : mayWaive k x y z i t) :
    daily k x y z t ≤ ∏ q ∈ univ.erase i,
      if seen z q (t+1) then rawFactor k x (y q) j (t+1) else 1 := by
  refine le_trans ((cheapest_exists k x y z t).choose_spec.2 {i} (by simp [optionsAt,h])) ?_
  unfold optionPrice
  rw [←prod_erase_mul _ _ (mem_univ i)]
  simp only [datedFee,mem_singleton,not_true_eq_false,and_false,if_false,mul_one]
  apply le_of_eq
  apply prod_congr rfl
  intro q hq
  simp [(mem_erase.mp hq).1]

theorem daily_bound (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (p : Profile) :
    cost k p x y z ≤ (∏ d ∈ range (j+1), daily k x y z d) *
      ∑ A ∈ maskSet k p x y z, rankPrice j A := by
  rw [mul_sum]
  let w := fun (_ : ℕ → Finset (Fin n)) i d => i ∈ cheapest k x y z d
  have pay (d : ℕ) := (mem_filter.mp (cheapest_mem k x y z d)).2
  have h := dated_le (k:=k) (p:=p) (x:=x) (y:=y) (z:=z) hn long hj w
    (fun _ _ _ _ i d m => (pay d).2 i m)
    (fun _ _ _ d m l => card_le_one.mp (pay d).1 _ m _ l)
  exact h

#print axioms daily_skip
#print axioms daily_bound
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
