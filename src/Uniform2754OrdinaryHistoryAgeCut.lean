import Uniform2754OrdinaryHistoryAgeRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Upper envelope for a cohort with unknown release slot in [0,3]. -/
def cohort (a t r : ℕ) :=
  firstCharge r (t-(4*a+4)) (t-(4*a+1))

theorem cohortBound (a b t i r : ℕ) (m : Bool) (hi : i < 4) (hr : 0 < r) :
    ageRate b t (.released a i r m) ≤ (cohort a t r:ℚ)/2048 := by
  unfold ageRate
  dsimp
  apply le_trans (b:=((firstCharge r (t-(4*a+i+1)) (t-(4*a+i+1)):ℕ):ℚ)/2048)
  · have hp : 1 ≤ (prepaid r m : ℚ) := by
      norm_cast
      unfold prepaid
      split <;> omega
    exact div_le_self (by positivity) hp
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  unfold cohort firstCharge
  split_ifs <;> first | exact Nat.zero_le _ | omega | exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cohortFee (a i r : ℕ) (m : Bool) (hi : i < 4) (hr : 0 < r)
    (c : Wide.Ticket) (y : Bool) :
    agedPair (.released a i r m) none (some c) y ≤
      fee (32+c.d.val) c.j (options 8 c.j c.n)
        ((cohort a (32+c.d.val+1+c.j) r:ℚ)/2048) y :=
  feeMono (cohortBound a 8 _ i r m hi hr) _ _ _ _

theorem feeZero (i j : ℕ) (D : Finset ℤ) (y : Bool) :
    fee i j D 0 y = 0 := by
  unfold fee
  split_ifs <;> simp [reused, Full2754.Positive.reused]

theorem ticketAgeCut (a i r : ℕ) (m : Bool) (c : Wide.Ticket)
    (h : 32+c.d.val+c.j < 4*a+i+minimumAge r) (y : Bool) :
    agedPair (.released a i r m) none (some c) y = 0 := by
  rw [agedPair,ageZero (by omega),feeZero]

theorem ticketScoreCut (i r : ℕ) (m : Bool) (c : Wide.Ticket)
    (hx : (options 8 c.j c.n).Nonempty)
    (h : 2^(10-(minimumAge r+i-(4+c.d.val))) - 2 < c.n) (y : Bool) :
    agedPair (.released 7 i r m) none (some c) y = 0 := by
  apply ticketAgeCut
  obtain ⟨x,hx⟩ := hx
  have w := (mem_filter.mp hx).2
  change Wave.amount 512 10 c.j x - 2 = c.n at w
  have := c.small
  have hw := Wave.widthLimit 512 10 c.j x (by omega)
  by_contra! e
  have hl : 2^(10-c.j) ≤ 2^(10-(minimumAge r+i-(4+c.d.val))) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem ordinaryCut (i : ℕ) (m : Bool) (c : Wide.Ticket)
    (hx : (options 8 c.j c.n).Nonempty)
    (h : 2^(4+c.d.val) - 2 < c.n) (y : Bool) :
    agedPair (.released 7 i 1 m) none (some c) y = 0 := by
  apply ticketScoreCut _ _ _ _ hx
  have e : minimumAge 1 = 10 := rfl
  have l : 2^(10-(minimumAge 1+i-(4+c.d.val))) ≤ 2^(4+c.d.val) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms cohortFee
#print axioms ticketScoreCut
#print axioms ordinaryCut
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
