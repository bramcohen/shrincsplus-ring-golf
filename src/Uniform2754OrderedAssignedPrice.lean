import Uniform2754OrderedAssignedSlot
import Uniform2754OrderedFamilyBound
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
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Continuing (tickets)









open _root_.Uniform2754.PriceBridge.OrderedReserve (pinSets closedPin)

variable {shape : List Tile} {z : Core k} {U : Fin n → Finset (Core k)}
    {st : Fin n → Status} {a : Fin n}


variable {price : Fin n → ℚ} {dates : Fin n → ℤ} {inner : Fin n}

theorem assignedFamily (f : Fin shape.length ↪ Fin n) (last : Fin shape.length)
    (packet : LivePacket k U (routeOf k z) j price st dates inner)
    (one : (Fintype.piFinset (tickets (pinSets j z U shape f))).Nonempty)
    (short : lag ≤ 3) (lo : 26 ≤ j) (hi : j+1+lag ≤ 32)
    (normal : ∀ i,i≠last → (shape.get i).1 ≤ 8 ∧ (shape.get i).2 < size (shape.get i).1) :
    Family (routeOf k z) j (j+1+lag) k (pinSets j z U shape f) (f last)
      (assigned f st j lag) (assignedSet f st j lag z U) := by
  refine ⟨one,?_,?_,?_,?_⟩
  · rw [assigned,roleImage]
    rfl
  · rw [assigned,roleImage]
    rfl
  · intro x
    rw [assignedSet,roleImage]
    rfl
  intro b ne
  obtain ⟨y,hy⟩ := one
  exact assignedSlot f (packet.stage b) ⟨y b,Fintype.mem_piFinset.mp hy b⟩ short lo hi
    (fun i eq => normal i (fun h => ne (eq.symm.trans (congrArg f h))))

def assignmentFits (f : Fin shape.length ↪ Fin n) (last : Fin shape.length)
    (st : Fin n → Status) (j lag : ℕ) (R : ℚ) :=
  let D := assigned f st j lag
  ∃ (e : Option (Fin n) ≃ Fin (n+1)) (bill : (Fin n → ℕ) → ℚ),
    (∀ r∈choices D,(fees D r).Fits e (f last) j (j+1+lag) (shape.get last).1 lag (bill r)) ∧
    familyCost D bill ≤ R

theorem assignedPrice (f : Fin shape.length ↪ Fin n) (last : Fin shape.length)
    (packet : LivePacket k U (routeOf k z) p.val price st dates inner)
    (one : (Fintype.piFinset (tickets (pinSets p.val z U shape f))).Nonempty)
    (short : lag ≤ 3) (lo : 26 ≤ p.val) (hi : 4*B ≤ 32) (time : 4*B=p.val+1+lag)
    (normal : ∀ i,i≠last → (shape.get i).1 ≤ 8 ∧ (shape.get i).2 < size (shape.get i).1)
    (small : (shape.get last).1 ≤ 8) (edge : (shape.get last).2=size (shape.get last).1)
    (ranks : Ranks (Fin n)) (x : Ticket) {R : ℚ} (fit : assignmentFits f last st p.val lag R) :
    switched p B z ranks x (pinSets p.val z U shape f) (f last) (shape.get last).1 ≤ R := by
  have h := assignedFamily f last packet one short lo (by omega) normal
  rw [←time] at h
  obtain ⟨e,bill,pay,limit⟩ := fit
  rw [←time] at pay
  have stage := packet.stage (f last)
  refine (Family.bound e z ranks x lo hi short small time
    (closedPin f last stage.closed (stage.ceiling.trans (Nat.le_add_right _ _))) ?_ h bill pay).trans limit
  intro y hy
  rw [←edge]
  exact (mem_filter.mp hy).2 last rfl
#print axioms assignedPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
