import Uniform2754OrderedContractDominate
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

def ageRate (d lag badge : ℕ) :=
  if d < 3 then 2*badge else if d=3 ∧ lag≠0 then
    (if lag=3 ∧ badge≠1 then 4 else 2) else 1

def threshold (d lag cap : ℕ) :=
  if d=0 then (if lag=0 then 9-cap else 7+lag)
  else if d=1 then 5+lag-cap else 0

variable {b a i lag rad cap m : ℕ} {paid : Bool}

theorem age_units (ha : a ≤ b) (hi : i < 4) (ok : Available rad i paid) :
    Reentry.Partial.Ordered.units lag (4*(b+1)) (4*a+i+1) rad ≤
      ageRate (b-a) lag (premium rad paid) * prepaid rad paid := by
  have h1 : 4*(b+1) < 4*a+i+1+12 ↔ b-a < 3 := by omega
  have h2 : 4*(b+1) < 4*a+i+1+16 ↔ b-a ≤ 3 := by omega
  unfold Reentry.Partial.Ordered.units ageRate
  simp only [h1,h2]
  rcases ok.1 with rfl | rfl | rfl <;> cases paid <;>
    norm_num [premium,prepaid,Reentry.Partial.Ordered.tag] <;> split_ifs <;> omega

theorem age_allowed (ha : a ≤ b) (hi : i < 4)
    (tagged : b-a ≤ 1 → Reentry.Partial.Ordered.tag rad ≤ cap)
    (h : Reentry.Partial.Ordered.allowed lag (4*(b+1)) m (4*a+i+1) rad) :
    threshold (b-a) lag cap ≤ m := by
  obtain ⟨h0,h1⟩ := h
  unfold threshold
  split_ifs at * <;> omega

theorem age_release (ha : a ≤ b) (hi : i < 4) (ok : Available rad i paid) :
    releaseRate lag (4*(b+1)) (4*a+i+1) rad / (prepaid rad paid : ℚ) ≤
      (ageRate (b-a) lag (premium rad paid) : ℚ)/2048 := by
  apply (div_le_iff₀ (prepaidPos ok)).mpr
  unfold releaseRate
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast age_units (lag:=lag) ha hi ok)
    (by norm_num)

#print axioms age_release
#print axioms age_allowed
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
