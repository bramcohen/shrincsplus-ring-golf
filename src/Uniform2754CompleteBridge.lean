import Uniform2754CompleteRoute
import Uniform2754CompleteRouted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary

open Reentry.Partial Reentry.Paired
variable {g : List Tile} {p : Fin 44} {m : Fin 9}

/-- Once the carrier departs early, the old owner's first ten
generations are unavailable to any other sibling cone. -/
def retired (i : Fin n) (p : Fin 44) (s : ℕ) (k : Fin 3) (x : Ticket)
    (w : Bucket n × Ticket) :=
  let d := stopIndex p.val s w.2
  d < s → Retired k p.val d (force p.val d (len s d) x) (w.1 i)

theorem placedRetired {s d : ℕ} (i : Fin n) (hi : p.val+1+s < 44)
    (small : s ≤ 8) (hd : d ≤ s) (a : Bucket n) (z : Ticket)
    (start : (firstFrame k x p.val).atSite s
      ((Event.path k (a i)).site (p.val+1+s)) (1024+size s)) :
    let y := force p.val d (len s d) x
    retired i p s k x (place i p s d k y a (force p.val d (len s d) z)) := by
  intro y
  unfold retired
  rw [placedStop i hd (by omega)]
  dsimp only
  intro early
  have hit : (firstFrame k y p.val).atSite s
      ((Event.path k (a i)).site (p.val+1+s)) (↑(1024+2^s:ℕ)) := by
    unfold y
    rw [pastFrame (forcedPast k p.val d (len s d) x).1]
    push_cast
    exact start
  simp only [place,if_pos early]
  intro u ne l low q child
  exact retiredTree (anchor k y p.val)
    (targetTurn p.val d (len s d) (by unfold len;omega) (by unfold len;omega) k x)
    hit small early ne low child

def routedScore (i : Fin n) (p : Fin 44) (s : ℕ) (k : Fin 3) : Score n :=
  fun x _ z => Masks.ind (test i p s k x z ∧ seam i p s k x z ∧ retired i p s k x z)

/-- A concrete upper score on all real slots and one relative ticket.
No independence of ranks across earlier tests is required. -/
theorem routedCost
    (legal : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g)
    (last : p.val+1+generation g < 44) (small : generation g ≤ 8)
    (h : g.length ≤ n) (hn : 0 < n)
    (near : Fin g.length) (key : g.get near = (generation g,size (generation g))) :
    avg (drawPrice k n p.val g) ≤
      avg (fee k p h hn (routedScore (Fin.castLEEmb h near) p (generation g) k)) := by
  apply routeTransfer legal (by omega) h hn near key
  intro d hd x R _ y a ha
  have mark := nearStart (representative k hn p.isLt x R) h near key a ha
  rw [←avgConst (A:=Ticket) (Masks.ind _)]
  apply avgMono
  intro z
  exact indicMono fun ok =>
    ⟨placedTest _ last hd a z mark ok,placedSeam _ last small hd a z mark ok,
      placedRetired _ last small hd a z mark⟩

#print axioms routedCost
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
