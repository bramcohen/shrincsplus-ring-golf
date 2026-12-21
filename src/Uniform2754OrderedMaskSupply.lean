import Uniform2754OrderedMarkerRoles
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

theorem maskFixed (free : Exposed k (p.val+1+g) H) :
    FixedMarker (Event.path k x) p.val (g+1) (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.mask k x p g) (batchOf H)
      (AnyCut.normal ((Event.path k x).site 0) 0 (p.val+1) ((Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.mask k x p g x).site (p.val+1)))
      (fun _ => (firstFrame k x p.val).turnBit true) := by
  constructor
  · intro V sub same
    apply sparsity (free.later (show p.val+1+g ≤ p.val+1+(g+1) by omega)) V sub
    intro a ha b hb
    refine ⟨rfl,fun l lo hi => ?_⟩
    have eq := (same a ha b hb).2 l lo hi
    have copy (y : Ticket) : (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.mask k x p g y).dir l=(Event.path k y).dir l := by
      simp [Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.mask,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.walk,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.travel,show ¬ l < p.val by omega,show l≠p.val by omega,
        show ¬ l < p.val+1+g by omega,show l≠p.val+1+g by omega]
    rwa [copy,copy] at eq
  · intro y _
    exact congrArg (AnyCut.normal ((Event.path k x).site 0) 0 (p.val+1))
      (FrameOf.siteUnique (maskSite p k x y g) (maskSite p k x x g))
  intro y _ b hb
  simp only [Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.mask,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.walk,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.travel,if_neg (show ¬ p.val+1+b < p.val by omega),
    if_neg (show p.val+1+b≠p.val by omega)]
  split
  · rfl
  next h => rw [if_pos (by omega)]

theorem maskSupplied {G : ℕ} (free : Exposed k (p.val+1+g) H)
    (one : (batchOf H).Nonempty) (lo : 26 ≤ p.val) (hi : p.val+1≤32)
    (first : p.val+1 ≤ s) (lag : s ≤ p.val+1+3) (small : g≤8) :
    Supplied (Event.path k x) s G d (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.mask k x p g) (batchOf H)
      (fun b => b=false) (laneFee p.val s (g+1) 10) := by
  obtain ⟨y,hy⟩ := one
  exact (maskFixed (x:=x) free).mask lo hi first lag (by omega) hy (maskSite p k x y g)
#print axioms maskSupplied
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
