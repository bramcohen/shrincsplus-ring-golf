import Uniform2754OrderedContractLimits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}

open Reentry.Uniform2754.HighSource.Rolling

open Colors CarrierPaid CarrierRolled CarrierAccept

namespace CensusSum

attribute [local instance] laneFinite
namespace Contract

open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional

def directOffer (b lag m : ℕ) : Status → ℚ × Op
  | .pending => simpleOffer (1/2048) (1/2048)
  | .centered => centerOffer lag
  | .released a _ rad paid =>
    if a=b ∧ lag≠0 then boost (if paid then 4 else 1) (offer 0 lag 0 m 2)
    else offer (b-a) lag (Reentry.Partial.Ordered.tag rad) m (ageRate (b-a) lag (premium rad paid))

variable {b lag m j : ℕ} {st : Fin n → Status}

theorem direct_le (eq : j+1+lag=4*(b+1)) (ok : validStatus st j) (i : Fin n) :
    SlotBelow (slotPair j lag m (st i)) (directOffer b lag m (st i)) := by
  cases he : st i with
  | pending => exact pending_bound j lag m
  | centered => exact centered_bound j lag m
  | released a l rad paid =>
    obtain ⟨hi,ha,av⟩ := ok i a l rad paid he
    rw [directOffer]
    split
    · rename_i h
      obtain ⟨rfl,late⟩ := h
      exact current_partial eq late hi av
    apply previous_bound eq (by omega) hi av _ le_rfl
    intro _
    rcases av.1 with rfl | rfl | rfl <;> decide

def directQuote (b j lag m : ℕ) (T : Table) (st : Fin n → Status) :=
  if validStatus st j then foldedQuote m (fun i => directOffer b lag m (st i)) T else 0

theorem direct_nn (eq : j+1+lag=4*(b+1)) {T : Table} (ht : 0 ≤ T) (st : Fin n → Status) :
    0 ≤ directQuote b j lag m T st := by
  unfold directQuote
  split
  · rename_i ok
    have h := below_fold (fun i => slotPair j lag m (st i))
      (fun i => directOffer b lag m (st i)) (direct_le eq ok) (List.finRange n) m T T ht le_rfl
    exact mul_nonneg (by positivity : (0:ℚ) ≤ m.factorial) ((h.1.trans h.2) _)
  exact le_rfl

theorem direct_budget (p : Fin 44) (m : Fin 9)
    (eq : p.val+1+lag=4*(b+1)) (hs : p.val+1+lag<36)
    (A : Book n (p.val+1+lag)) (C : Book (n+1) (p.val+1+lag))
    (T : Table)
    (le : bank p.val lag A C
      (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val)
      (m.val+3) ≤ T) :
    assignmentBudget n p (b+1) m (directQuote b p.val lag (m.val+3) T) := by
  apply assignment p (b+1) m _ lag (by omega) (by omega) hs A C T le
  intro st ok
  exact ⟨_,direct_le eq ok,by rw [directQuote,if_pos ok]⟩

#print axioms direct_nn
#print axioms direct_budget
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
