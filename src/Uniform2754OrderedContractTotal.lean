import Uniform2754OrderedContractFiber
import Uniform2754OrderedContractTally
import Uniform2754OrderedDivided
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

open _root_.Uniform2754.OrderedAssign.Prefix

/-- Contract the sum over injections against one fixed terminal table. -/
theorem weightedTally (W w : Fin n → ℚ) (r : Fin n → Op)
    (T : Table) (c : Census) (m : ℕ) :
    (∑ f : Fin m ↪ Fin n, (∏ i, W (f i)) *
      (compose n (outside f r) T c / (∏ a, if a ∈ _root_.Uniform2754.OrderedAssign.Prefix.used f then 1 else w a))) =
    (m.factorial:ℚ) * tally W (adjusted w r) univ m T c := by
  let B (S : Finset (Fin n)) := compose n (keep (univ \ S) (adjusted w r)) T c
  have eq (f : Fin m ↪ Fin n) :
      compose n (outside f r) T c / (∏ a, if a ∈ _root_.Uniform2754.OrderedAssign.Prefix.used f then 1 else w a) = B (_root_.Uniform2754.OrderedAssign.Prefix.used f) := by
    unfold B
    rw [complement,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rfl
  simp only [eq]
  rw [weightedSets,tally,sumOp]
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,B]

#print axioms weightedTally
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
