import Uniform2754OrderedContract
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

theorem mulNat (A : Op) (n : ℕ) (T : Table) (c : Census) :
    (A * (n : Op)) T c = (n : ℚ) * A T c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,mul_add,mul_one,LinearMap.add_apply,Pi.add_apply,ih]
    ring

theorem sumOp {I : Type} [DecidableEq I] (s : Finset I) (a : I → Op) (T : Table) (c : Census) :
    (∑ i ∈ s,a i) T c = ∑ i ∈ s,a i T c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,LinearMap.add_apply,Pi.add_apply,ih]

theorem divided (f : ℕ) (T : Table) (c : Census) :
    (free ^ f) T c / f.factorial =
      ∑ i ∈ range (f+1),
        (single .centered ^ i * ordinary ^ (f-i)) T c / (f-i).factorial / i.factorial := by
  rw [free_pow,sumOp,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ f := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have eq : (f.choose i : ℚ) * (i.factorial : ℚ) * ((f-i).factorial : ℚ) = (f.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have nn : (f.choose i : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [mulNat,←eq]
  field_simp

#print axioms divided
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
