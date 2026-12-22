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

def row (D : Choice) (l : Lane) :=
  ∑ i ∈ D.options, D.weight i * select (D.accept i) (D.charge i) l

theorem offPin {shape : List Tile} (f : Fin shape.length ↪ Fin n)
    (st : Fin n → Status) (j lag g : ℕ) (a b : Fin n)
    (h : role f b = none) (hb : b ≠ a) :
    combined (assigned f st j lag) a j (j+1+lag) g b = row (statusChoice j lag (st b)) := by
  funext l
  simp only [combined,average,markedRow,if_neg hb,assigned,h,Option.elim,row]

theorem step_add (r s : Lane → ℚ) :
    step (fun l => r l + s l) = step r + step s := by
  ext T c
  simp only [LinearMap.add_apply,Pi.add_apply,step_apply,add_mul,sum_add_distrib]

theorem step_scale (a : ℚ) (r : Lane → ℚ) :
    step (fun l => a * r l) = a • step r := by
  ext T c
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,step_apply,mul_sum,mul_assoc]

theorem used (r : ℚ) : step (usedRate r) = 1 + r • free := by
  rw [← skip, single, free, ← step_scale, ← step_add]
  congr 1
  funext l
  cases l <;> simp [usedRate]

theorem pending (j lag : ℕ) :
    step (row (statusChoice j lag .pending)) = 1 + (1/2048:ℚ) • free := by
  rw [← used]
  congr 1
  funext l
  simp [row,statusChoice,Choice.single,select]

theorem released (j lag a i rad : ℕ) (paid : Bool) :
    step (row (statusChoice j lag (.released a i rad paid))) =
      1 + releaseRate lag (j+1+lag) (4*a+i+1) rad • free := by
  rw [← used]
  congr 1
  funext l
  simp [row,statusChoice,Choice.single,select]

theorem cold (r : ℚ) :
    step (select (fun b => b=false) (usedRate r)) = 1 + r • ordinary := by
  rw [← skip, single, ordinary, ← step_scale, ← step_add]
  congr 1
  funext l
  cases l <;> simp [select,usedRate]

theorem hot :
    step (select (fun b => b=true) (fun _ => 1)) = single .centered := by
  unfold single
  congr 1
  funext l
  cases l <;> simp [select]

#print axioms offPin
#print axioms released
#print axioms cold
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
