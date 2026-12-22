import Uniform2754OrderedStartIdle
import Uniform2754OrderedStartGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid
open _root_.Uniform2754.OrderedStart.Pivot (extraNN excessNN baseNN)

theorem jointRateNN (k : Fin 3) (s j : ℕ) (P : Ticket → Prop) (H : Fin n → Ticket → Prop)
    (w : Contacts.Path) (xs : List (Cover.Mark (Fin n))) (R : Finset (Fin n)) :
    0 ≤ jointRate k s j P H w xs R := by
  unfold jointRate
  refine div_nonneg (mul_nonneg (mul_nonneg (massNN _ _) (prod_nonneg fun _ _ => massNN _ _))
    (mul_nonneg (pow_nonneg (baseNN _) _) ?_)) (by positivity)
  exact add_nonneg zero_le_one (sum_nonneg fun _ h =>
    _root_.Uniform2754.OrderedStart.Pivot.extraNN (fun _ _ => excessNN _ _) (mem_powerset.mp (mem_filter.mp h).1))

variable {u : Archive n} {g : ℕ} {bs : List ℕ} {T K : Finset (Fin n)}
    {c : Fin n → Coins.Account} {E : ℕ → ℕ → ℚ}

theorem priceNN (S : Fin n → Finset Seed) (good : ∀ i, Account.sound (c i))
    (pos : 0 ≤ E K.card (T.card-K.card)) : 0 ≤ u.price S c s g bs T K E := by
  unfold Archive.price Account.ledger
  dsimp only
  split
  · exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => solvent (good i) _ _ _)
      (prod_nonneg fun _ _ => traceNN)) pos
  exact le_rfl

theorem priceSelected (S : Fin n → Finset Seed) (h : Fin n → Bool) (t : Tape) :
    let R := occupied (u.initial g bs T K)
    u.price (selected B s (Density.expand S R) R h t) c s g bs T K E =
      u.price S c s g bs T K E := by
  dsimp only
  unfold Archive.price Account.ledger
  dsimp only
  split
  · congr 2
    apply prod_congr rfl
    intro i _
    change Account.reserve _ _ _ (u.initial g bs T K i) = Account.reserve _ _ _ (u.initial g bs T K i)
    by_cases a : u.initial g bs T K i = .none
    · have m : i ∉ occupied (u.initial g bs T K) := by simp [occupied,a]
      rw [selected,if_neg m,Density.expand,if_neg m]
    simp only [Account.reserve,if_neg a]
  rfl

set_option maxRecDepth 1000000 in
theorem readySelected (hs : s ≤ 36) (S : Fin n → Finset Seed) (R : Finset (Fin n))
    (h : Fin n → Bool) (hot : ∀ i, h i = true → i ∈ R) (t : Tape) (i : Fin n) :
    Account.ready (goal B t) s (selected B s (Density.expand S R) R h t i)
      (siteAccount B s (2^46) (h i)) := by
  intro V sub
  cases a : h i with
  | false => simp only [siteAccount];trivial
  | true =>
    have e := hot i a
    rw [selected,if_pos e,Density.expand,if_pos e,a] at sub
    have same (x : Seed) (hx : x ∈ V) : (play x).site s = (goal B t).site s := by
      have m := @sub x hx
      simp only [Density.poolAt,mem_inter,mem_sitePool] at m
      exact (CarrierTapePaid.live_iff (play x) (goal B t) s).mp m.2
    simp only [siteAccount,if_true]
    exact ⟨sparseMono play (Density.pointFree hs univ ((goal B t).site s))
      (fun x hx => mem_filter.mpr ⟨mem_univ _,same x hx⟩) le_rfl,same⟩

#print axioms Seeds.jointRateNN
#print axioms Seeds.priceNN
#print axioms Seeds.priceSelected
#print axioms Seeds.readySelected
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
