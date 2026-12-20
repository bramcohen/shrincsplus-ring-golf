import Uniform2754IncompletePrefixRateCounts
import Uniform2754IncompletePrefixRateTier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {x : Ticket}

def profileOf (z : Stopped.Term k q j.val x) := counts univ z.state.rate

def profileMass (S : Finset (Stopped.Term k q j.val x)) (v : RateCounts) :=
  ∑ z ∈ S.filter (fun z => profileOf (j:=j) z = v), z.weight

theorem rawProfiles (k : Fin 3) (j : Fin 44) (hn : 0 < q) (x : Ticket) (d : ℕ) :
    rawMoment k j hn x d =
      ∑ v ∈ (Stopped.family k x hn j.isLt).image (profileOf (j:=j)),
        profileMass (j:=j) (Stopped.family k x hn j.isLt) v * v.vector d := by
  unfold rawMoment
  rw [←sum_fiberwise_of_maps_to (g:=profileOf (j:=j))
    (t:=(Stopped.family k x hn j.isLt).image (profileOf (j:=j)))
    (fun z hz => mem_image_of_mem _ hz)]
  refine sum_congr rfl fun v _ => ?_
  rw [profileMass,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  have eq := (mem_filter.mp hz).2
  rw [vectorEq _ (rateTier z)]
  exact congrArg (fun t : RateCounts => z.weight * t.vector d) eq

#print axioms rawProfiles
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
