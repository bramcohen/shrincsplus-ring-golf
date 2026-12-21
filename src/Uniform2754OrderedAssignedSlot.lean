import Uniform2754OrderedHelperStatus
import Uniform2754OrderedContinuingPins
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

def role (f : Fin shape.length ↪ Fin n) (a : Fin n) : Option (Fin shape.length) :=
  if h : ∃ i,f i=a then some h.choose else none

theorem roleImage (f : Fin shape.length ↪ Fin n) (i : Fin shape.length) :
    role f (f i) = some i := by
  have h : ∃ j,f j=f i := ⟨i,rfl⟩
  rw [role,dif_pos h,f.injective h.choose_spec]

def tileChoice (j s : ℕ) (t : Tile) : Choice :=
  .single (fun b => b=false) (laneFee j s t.1 (if t.2=0 then 9 else 10))

def assigned (f : Fin shape.length ↪ Fin n) (st : Fin n → Status) (j lag : ℕ) (a : Fin n) :=
  (role f a).elim (statusChoice j lag (st a))
    (fun i => tileChoice j (j+1+lag) (shape.get i))

def assignedSet (f : Fin shape.length ↪ Fin n) (st : Fin n → Status) (j lag : ℕ)
    (z : Core k) (U : Fin n → Finset (Core k)) (a : Fin n) : Ticket → ℕ → Finset (Core k) :=
  (role f a).elim (statusSet k (U a) j lag (st a))
    (fun _ _ _ => pinSets j z U shape f a)

theorem assignedSlot (f : Fin shape.length ↪ Fin n)
    (e : Slice k (U a) (routeOf k z) j P (st a))
    (one : (population k (pinSets j z U shape f a)).Nonempty)
    (short : lag ≤ 3) (lo : 26 ≤ j) (hi : j+1+lag ≤ 32)
    (normal : ∀ i,f i=a → (shape.get i).1 ≤ 8 ∧ (shape.get i).2 < size (shape.get i).1) :
    Slot (routeOf k z) j (j+1+lag) k (pinSets j z U shape f a)
      (assigned f st j lag a) (assignedSet f st j lag z U a) := by
  by_cases h : ∃ i,f i=a
  · obtain ⟨i,rfl⟩ := h
    rw [assigned,assignedSet,roleImage]
    obtain ⟨small,outer⟩ := normal i rfl
    have closed := closedPin (z:=z) (A:=U) f i e.closed (e.ceiling.trans (Nat.le_add_right _ _))
    refine Slot.marked (δ:=if (shape.get i).2=0 then 9 else 10) one closed lo (by omega)
      (by omega) (by omega) small outer ?_ ?_ ?_
    · split <;> simp
    · intro eq
      rw [if_pos eq]
    exact fun y hy => (mem_filter.mp hy).2 i rfl
  have eq : pinSets j z U shape f a = U a :=
    filter_true_of_mem fun _ _ i hi => (h ⟨i,hi⟩).elim
  rw [assigned,assignedSet,role,dif_neg h,eq]
  rw [eq] at one
  exact Slot.unmarked e one short lo hi
#print axioms assignedSlot
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
