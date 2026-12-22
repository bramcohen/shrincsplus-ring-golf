import Uniform2754OrderedCombined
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

abbrev Op := Module.End ℚ Table

def step (r : Lane → ℚ) : Op where
  toFun := advance r
  map_add' := by
    intro X Y
    funext c
    simp only [advance,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro a X
    funext c
    simp only [advance,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun l _ => mul_left_comm ..

theorem step_apply (r : Lane → ℚ) (T : Table) (c : Census) :
    step r T c = ∑ l,r l * T (increment l c) := rfl

theorem steps_commute (r t : Lane → ℚ) : Commute (step r) (step t) := by
  have swap (l m : Lane) (c : Census) :
      increment m (increment l c) = increment l (increment m c) := by
    simp only [increment]
    congr 1 <;> exact Nat.add_left_comm ..
  change step r * step t = step t * step r
  ext T c
  simp only [Module.End.mul_apply,step_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro m _
  rw [swap,mul_left_comm]

def single (l : Lane) := step fun i => if i=l then 1 else 0

theorem single_apply (l : Lane) (T : Table) (c : Census) :
    single l T c = T (increment l c) := by
  simp [single,step_apply]

theorem skip : single .none = 1 := by
  ext T c
  rw [single_apply]
  simp [increment,takeBit]

/-- A free helper can occupy a center or any of the four other lanes. -/
def ordinary := step fun l => if l=.none ∨ l=.centered then 0 else 1
def free := step fun l => if l=.none then 0 else 1

theorem free_eq : free = single .centered + ordinary := by
  ext T c
  simp only [free,single,ordinary,LinearMap.add_apply,Pi.add_apply,step_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  cases l <;> simp

theorem free_pow (f : ℕ) :
    free ^ f = ∑ i ∈ range (f+1),
      single .centered ^ i * ordinary ^ (f-i) * (f.choose i : Op) := by
  have h : Commute (single .centered) ordinary := steps_commute _ _
  rw [free_eq,h.add_pow]

#print axioms free_pow
#print axioms skip
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
