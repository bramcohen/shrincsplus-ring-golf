import Uniform2754OrderedForcedCarrier
import Uniform2754OrderedSurvivorForced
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

theorem turnMatch (stop : pattern p.val d (len g d) x)
    (b : ℕ) (le : b < min g (d+1)) :
    (!(Event.turn x p.val)) = (Event.path k x).dir (p.val+1+b) ↔ b < d := by
  have h := stop b le
  change (!(Event.turn x p.val)) = Event.turn x (p.val+1+b) ↔ _
  cases a : Event.turn x p.val <;> cases c : Event.turn x (p.val+1+b) <;>
    simp [a,c] at h ⊢ <;> omega

theorem switchBit (y : Ticket) (b : ℕ) (hb : b<g) :
    (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).dir
      (p.val+1+b) = !(Event.turn x p.val) := by
  have e : (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).dir
      (p.val+1+b) = (firstFrame k x p.val).turnBit false := by
    simp [Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.walk,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.travel,
      show ¬ p.val+1+b < p.val by omega,show p.val+1+b≠p.val by omega,
      show p.val+1+b < p.val+1+g by omega]
  rw [e]
  change (if !(Event.turn x p.val) then !false else false) = _
  cases Event.turn x p.val <;> decide

theorem switchCarried (stop : pattern p.val d (len g d) x)
    (ex : Exposed k (p.val+1+g) H) (before : lag ≤ d) (le : d ≤ g)
    (hi : p.val+1+g ≤ 44) (late : d=g ∨ 36 ≤ p.val+1+d) :
    Carried (Event.path k x) (p.val+1+lag) (g-lag) (d-lag)
      (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g) (batchOf H) := by
  have time : p.val+1+lag+(g-lag) = p.val+1+g := by omega
  refine forcedCarrier (j:=g-lag) (fun _ => !(Event.turn x p.val))
    (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Nat.add_assoc (p.val+1) lag,turnMatch stop _ (by omega)]
    omega
  · rw [time]
    exact switchSparse ex
  · intro y _
    have all (r : ℕ) (hr : r ≤ lag) :
        (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).site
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
#print axioms switchCarried
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
