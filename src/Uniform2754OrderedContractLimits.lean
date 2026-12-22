import Uniform2754OrderedContractAge
import Uniform2754OrderedContractBoost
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

def offer (d lag cap m rate : ℕ) :=
  simpleOffer (if threshold d lag cap ≤ m then (rate:ℚ)/2048 else 0) ((rate:ℚ)/2048)

theorem age_offer {b a i lag rad cap m j : ℕ} {paid : Bool}
    (eq : j+1+lag = 4*(b+1)) (ha : a ≤ b) (hi : i < 4) (ok : Available rad i paid)
    (tagged : b-a ≤ 1 → Reentry.Partial.Ordered.tag rad ≤ cap)
    {x rate : ℕ} (one : 1 ≤ x)
    (le : ageRate (b-a) lag (premium rad paid) ≤ x*rate) :
    SlotBelow (slotPair j lag m (.released a i rad paid))
      (boost x (offer (b-a) lag cap m rate)) := by
  have pos := prepaidPos ok
  have bound : releaseRate lag (j+1+lag) (4*a+i+1) rad / (prepaid rad paid : ℚ) ≤
      (x:ℚ) * ((rate:ℚ)/2048) := by
    rw [eq]
    refine le_trans (age_release ha hi ok) ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  refine ⟨div_nonneg (fee_nn _ _ _ _ _) pos.le,?_,?_⟩
  · simp only [slotPair,sliceFee,boost,offer,simpleOffer,eq]
    unfold Reentry.Partial.Ordered.fee
    split
    · rename_i h
      rw [if_pos (age_allowed ha hi tagged h)]
      rw [eq] at bound
      exact bound
    rw [zero_div]
    split <;> positivity
  simp only [slotPair,boost,offer,simpleOffer,
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit,helper,
    released,smul_add,smul_smul]
  have inv : (prepaid rad paid : ℚ)⁻¹ ≤ (x:ℚ) := by
    have po : 1 ≤ prepaid rad paid := Nat.cast_pos.mp pos
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast po : (1:ℚ) ≤ prepaid rad paid)).trans
      (by exact_mod_cast one)
  rw [div_eq_mul_inv,mul_comm] at bound
  exact below_add (below_scale (inv_nonneg.mpr pos.le) inv below_one)
    (below_scale (mul_nonneg (inv_nonneg.mpr pos.le) (by unfold releaseRate; positivity))
      bound below_free)

#print axioms age_offer


variable {b i lag rad m j : ℕ} {paid : Bool}

theorem current_partial (eq : j+1+lag=4*(b+1)) (late : lag ≠ 0)
    (hi : i<4) (ok : Available rad i paid) :
    SlotBelow (slotPair j lag m (.released b i rad paid))
      (boost (if paid then 4 else 1) (offer 0 lag 0 m 2)) := by
  let x : ℕ := if paid then 4 else 1
  have hp : premium rad paid ≤ x := by
    unfold premium x
    have h := ok.1
    split <;> omega
  have step := age_offer (b:=b) (a:=b) (x:=x) (rate:=2) (m:=m)
    (cap:=Reentry.Partial.Ordered.tag rad) eq le_rfl hi ok (fun _ => le_rfl)
    (by unfold x;split <;> decide)
    (by simp only [Nat.sub_self,ageRate,show 0 < (3:ℕ) by decide,if_true];omega)
  cases paid <;> simpa [x,offer,threshold,late] using step

theorem tag_bound {cap : ℕ} (ok : Available rad i paid) (h : rad ≤ Paired.budget cap) :
    Reentry.Partial.Ordered.tag rad ≤ cap := by
  have r := ok.1
  unfold Paired.budget at h
  unfold Reentry.Partial.Ordered.tag
  split_ifs at h <;> omega

theorem previous_bound {a cap rate : ℕ}
    (eq : j+1+lag=4*(b+1)) (ha : a ≤ b) (hi : i<4) (ok : Available rad i paid)
    (h : b-a ≤ 1 → rad ≤ Paired.budget cap)
    (limit : ageRate (b-a) lag (premium rad paid) ≤ rate) :
    SlotBelow (slotPair j lag m (.released a i rad paid))
      (offer (b-a) lag cap m rate) := by
  have step := age_offer (x:=1) (m:=m) (rate:=rate) (cap:=cap) eq ha hi ok
    (fun le => tag_bound ok (h le)) le_rfl (by simpa using limit)
  simpa [boost,offer] using step

#print axioms current_partial
#print axioms previous_bound
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
