import Uniform2754OrderedContractRows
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

def compose : (n : ℕ) → (Fin n → Op) → Op
  | 0, _ => 1
  | n+1, r => compose n (fun i => r i.succ) * r 0

theorem run_eq (r : Fin n → Lane → ℚ) (T : Table) :
    run n r T = compose n (fun i => step (r i)) T ⟨0,0,0,0,0⟩ := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [run,compose,Module.End.mul_apply]
    exact ih _ _

def marked (j s g δ : ℕ) := step (select (fun b => b=false) (laneFee j s g δ))

variable {shape : List Tile} (f : Fin shape.length ↪ Fin n) (last : Fin shape.length)
    (st : Fin n → Status) (j lag g : ℕ)

def entry (a : Fin n) : Op :=
  if a=f last then marked j (j+1+lag) g 10 else
    (role f a).elim (step (row (statusChoice j lag (st a))))
      (fun i => marked j (j+1+lag) (shape.get i).1 (if (shape.get i).2=0 then 9 else 10))

theorem entry_eq (a : Fin n) :
    step (combined (assigned f st j lag) (f last) j (j+1+lag) g a) =
      entry f last st j lag g a := by
  unfold entry
  split
  · rename_i eq
    subst a
    unfold marked
    congr 1
    funext l
    simp [combined,average,markedRow,assigned,roleImage,tileChoice,Choice.single]
  rename_i ne
  cases h : role f a with
  | none => rw [offPin f st j lag g _ _ h ne]; rfl
  | some i =>
    simp only [Option.elim,marked]
    congr 1
    funext l
    simp [combined,average,markedRow,ne,assigned,h,tileChoice,Choice.single]

theorem assigned_run (T : Table) :
    run n (combined (assigned f st j lag) (f last) j (j+1+lag) g) T =
      compose n (entry f last st j lag g) T ⟨0,0,0,0,0⟩ := by
  rw [run_eq,funext (entry_eq f last st j lag g)]

#print axioms assigned_run
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
