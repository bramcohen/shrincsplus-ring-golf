import Uniform2754OrderedBoundarySupply
import Uniform2754OrderedSwitchPortion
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



variable {h : ℕ}



def portionAccept (h i : ℕ) : Bool → Prop := if i=h then fun b => b=true else fun b => b=false
def portionFee (h i : ℕ) : Lane → ℚ := if i=h then fun _ => 1 else usedRate (2/2048)

theorem portionSupply (ex : Exposed k (p.val+1+g) H)
    (short : h ≤ 3) (hi : p.val+1+g+h ≤ 32) (le : i ≤ h)
    (one : (portion k x p g h i H).Nonempty) :
    Supplied (Event.path k x) (p.val+1+g+h) 0 0
      (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g) (portion k x p g h i H) (portionAccept h i) (portionFee h i) := by
  have sp := portionSparse (x:=x) (i:=i) (h:=h) ex (by omega)
  have hit (y) (hy : y ∈ portion k x p g h i H) :
      (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).site (p.val+1+g+depth h i) =
        Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.target (Event.path k x) (p.val+1+g) h i :=
    (mem_filter.mp hy).2
  rcases lt_or_eq_of_le le with lt|rfl
  · rw [portionAccept,portionFee,if_neg lt.ne,if_neg lt.ne]
    simp only [depth,min_eq_right (show i+1 ≤ h by omega),←Nat.add_assoc,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.target,
      if_pos lt] at sp hit
    exact siblingSupply (date:=p.val+1+g+i) one hi (by omega) (by omega) sp hit
  rw [portionAccept,portionFee,if_pos rfl,if_pos rfl]
  simp only [depth,min_eq_left (Nat.le_succ _),Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.target,
    if_neg (lt_irrefl _)] at sp hit
  exact centeredSupply hi sp hit
#print axioms portionSupply
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
