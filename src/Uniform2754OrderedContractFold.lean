import Uniform2754OrderedContractTally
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

def includeSlot (p : ℚ × Op) (P : ℕ → Op) : ℕ → Op
  | 0 => P 0 * p.2
  | m+1 => P (m+1) * p.2 + p.1 • P m

def emptySlots (m : ℕ) : Op := if m=0 then 1 else 0

theorem compose_one (d : ℕ) : compose d (fun _ => 1) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [compose,ih,mul_one]

theorem tally_empty (W : Fin n → ℚ) (r : Fin n → Op) : tally W r ∅ = emptySlots := by
  funext m
  cases m with
  | zero =>
    have e : keep ∅ r = fun _ => 1 := by funext a; simp [keep]
    simp [tally,emptySlots,e,compose_one]
  | succ m =>
    have eq : (∅ : Finset (Fin n)).powersetCard (m+1) = ∅ :=
      powersetCard_eq_empty.mpr (by simp)
    simp [tally,eq,emptySlots]

theorem tally_fold (W : Fin n → ℚ) (r : Fin n → Op) (hr : ∀ a b, Commute (r a) (r b))
    (xs : List (Fin n)) (hx : xs.Nodup) :
    tally W r xs.toFinset =
      (xs.map fun a => (W a,r a)).foldr includeSlot emptySlots := by
  induction xs with
  | nil => simpa using tally_empty W r
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp hx
    simp only [List.toFinset_cons,List.map_cons,List.foldr_cons,← ih nd]
    funext m
    cases m with
    | zero => exact tally_zero W r hr (by simpa)
    | succ m => exact tally_succ W r hr (by simpa) m

theorem adjusted_commute (w : Fin n → ℚ) (r : Fin n → Lane → ℚ) (a b : Fin n) :
    Commute (adjusted w (fun i => step (r i)) a) (adjusted w (fun i => step (r i)) b) := by
  unfold adjusted Commute SemiconjBy
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [(steps_commute (r a) (r b)).eq,mul_comm (w a)⁻¹]

#print axioms adjusted_commute
#print axioms tally_fold
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
