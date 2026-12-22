import Uniform2754OrderedContractRun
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

theorem scaledCompose (w : Fin n → ℚ) (r : Fin n → Op) :
    compose n (fun a => w a • r a) = (∏ a, w a) • compose n r := by
  induction n with
  | zero => simp [compose]
  | succ n ih =>
    simp only [compose,Fin.prod_univ_succ]
    rw [ih (fun a => w a.succ) (fun a => r a.succ),smul_mul_assoc,mul_smul_comm,
      smul_smul,mul_comm (w 0)]

def keep (V : Finset (Fin n)) (r : Fin n → Op) (a : Fin n) :=
  if a ∈ V then r a else 1

def adjusted (w : Fin n → ℚ) (r : Fin n → Op) (a : Fin n) :=
  (w a)⁻¹ • r a

theorem complement (w : Fin n → ℚ) (r : Fin n → Op) (S : Finset (Fin n)) :
    compose n (keep (univ \ S) (adjusted w r)) =
      (∏ a, if a ∈ S then 1 else w a)⁻¹ •
        compose n (fun a => if a ∈ S then 1 else r a) := by
  rw [← Finset.prod_inv_distrib,← scaledCompose]
  congr 1
  funext a
  by_cases h : a ∈ S <;> simp [keep,adjusted,h]

#print axioms complement
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
