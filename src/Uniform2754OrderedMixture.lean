import Uniform2754OrderedLawStop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native


namespace Stopping
open Close

variable (B : ℕ) (s : Vector11) (z : Core k)
local notation "A" => Close.anchor 35 B z s

def stopAt (g : ℕ) (F : Ticket → ℚ) (x : Ticket) :=
  ∑ d ∈ range (g+1), F (force 35 d (len g d) x) / 2^(len g d)

/-- Batch membership is frozen before the randomly resampled turns. -/
theorem mixture {ι : Type} (S : Ticket → Finset ι) (F : Ticket → ι → Ticket → ℚ)
    (G : ι → ℕ) (bound : ∀ x, ∀ i ∈ S (clearTail (A x)), G i ≤ 8) :
    avg (fun x => ∑ i ∈ S (clearTail (A x)), F (clearTail (A x)) i (A x)) =
    avg (fun x => ∑ i ∈ S (clearTail (A x)), stopAt (G i) (F (clearTail (A x)) i) (A x)) := by
  have split (x : Ticket) (f : ι → ℚ) :
      ∑ i ∈ S (clearTail (A x)), f i =
      ∑ g ∈ range 9, ∑ i ∈ (S (clearTail (A x))).filter (fun i => G i = g), f i :=
    (sum_fiberwise_of_maps_to (g:=G) (t:=range 9)
      (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (bound x i hi))) f).symm
  simp_rw [split,sumAvg8]
  refine sum_congr rfl ?_
  intro g hg
  have lim := Nat.le_of_lt_succ (mem_range.mp hg)
  let H := fun y => ∑ i ∈ (S (clearTail y)).filter (fun i => G i = g), F (clearTail y) i y
  refine (anchored B s z g H lim).symm.trans ?_
  apply congrArg avg
  funext x
  unfold H
  have fixed (d : ℕ) := clearForce d (len g d) (by unfold len;omega) (A x)
  simp_rw [fixed,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2,stopAt]
#print axioms mixture
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
