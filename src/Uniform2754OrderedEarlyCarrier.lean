import Uniform2754OrderedSwitchCarrier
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


theorem patternLeaves (stop : pattern p.val d (len g d) x) (lt : d<g) :
    leaves (Event.path k x) p.val d := by
  intro b hb
  have e := stop b (show b < min g (d+1) by omega)
  unfold Reentry.Partial.frame FrameOf.turnBit
  change (if !(Event.turn x p.val) then !(Event.turn x (p.val+1+b)) else
    Event.turn x (p.val+1+b)) = true ↔ _
  cases a : Event.turn x p.val <;> cases c : Event.turn x (p.val+1+b) <;>
    simp [a,c] at e ⊢ <;> exact e

theorem earlyCarried (stop : pattern p.val d (len g d) x)
    (ex : Exposed k (p.val+1+(d+1)) H) (before : lag ≤ d) (le : d < g)
    (hi : p.val+1+d < 36) :
    Carried (Event.path k x) (p.val+1+lag) (g-lag) (d-lag)
      (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p (d+1)) (batchOf H) := by
  have time : p.val+1+lag+(d+1-lag) = p.val+1+(d+1) := by omega
  refine forcedCarrier (j:=d+1-lag) (fun _ => !(Event.turn x p.val))
    (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Nat.add_assoc (p.val+1) lag,turnMatch stop _ (by omega)]
    omega
  · rw [time]
    exact switchSparse ex
  · intro y _
    have all (r : ℕ) (hr : r ≤ lag) :
        (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p (d+1) y).site
          (p.val+1+r) = (Event.path k x).site (p.val+1+r) := by
      induction r with
      | zero => exact carryStarts _ _ _ _ _
      | succ r ih =>
        rw [←Nat.add_assoc,Path.follows,Path.follows,ih (by omega),switchBit y r (by omega),
          (turnMatch (k:=k) stop r (by omega)).mpr (by omega)]
    exact all lag le_rfl
  intro y _ b hb
  rw [Nat.add_assoc (p.val+1) lag]
  exact switchBit y _ (by omega)
#print axioms patternLeaves
#print axioms earlyCarried
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
