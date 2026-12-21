import Uniform2754OrderedRetiredPrice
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

theorem switchBase (stop : pattern p.val g (len g g) x) (k : Fin 3) (y : Ticket) :
    (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).site (p.val+1+g) = (Event.path k x).site (p.val+1+g) := by
  have all (r : ℕ) (hr : r ≤ g) :
      (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).site (p.val+1+r) = (Event.path k x).site (p.val+1+r) := by
    induction r with
    | zero => exact carryStarts _ _ _ _ _
    | succ r ih =>
      rw [←Nat.add_assoc,Path.follows,Path.follows,ih (by omega),switchBit y r (by omega),
        (turnMatch (k:=k) stop r (by omega)).mpr (by omega)]
  exact all g le_rfl

theorem switchVisible (hi : p.val+1+g+h ≤ 44) (z : Site) :
    Exposed k (p.val+1+g+h) (fun y => (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).site (p.val+1+g+h)=z) := by
  intro a ha n y b e
  suffices eq : (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g (Wide.replace y a b)).site (p.val+1+g+h) =
      (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).site (p.val+1+g+h) from eq.trans e
  have all (r : ℕ) (hr : r ≤ h) :
      (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g (Wide.replace y a b)).site (p.val+1+g+r) =
        (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).site (p.val+1+g+r) := by
    induction r with
    | zero => exact sameSwitch _ _ _ _ _ _
    | succ r ih =>
      rw [←Nat.add_assoc,Path.follows,Path.follows,ih (by omega),
        carryDir _ _ _ _ _ (by omega),carryDir _ _ _ _ _ (by omega),
        Wide.before y a b (by omega) (by omega)]
  exact all h le_rfl

theorem switchSparseLater (ex : Exposed k (p.val+1+g+h) H) :
    Sparse (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g) blank (batchOf H) (p.val+1+g+h) ((batchOf H).card:ℚ) := by
  intro V sub e
  apply sparsity ex V sub
  intro a ha b hb
  refine ⟨rfl,fun i lo hi => ?_⟩
  have eq := (e a ha b hb).2 i lo hi
  have lower : p.val+1+g ≤ i := by omega
  rw [carryDir _ _ _ _ _ lower,carryDir _ _ _ _ _ lower] at eq
  change Event.turn a i=Event.turn b i
  split at eq
  · simpa using eq
  exact eq
#print axioms switchBase
#print axioms switchVisible
#print axioms switchSparseLater
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
