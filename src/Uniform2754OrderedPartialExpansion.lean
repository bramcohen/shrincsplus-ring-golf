import Uniform2754OrderedPartialStop
import Uniform2754OrderedContinuingCell
import Uniform2754OrderedContinuingSplice
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace PartialWord
open Reentry.Paired.Forest
variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Path} {Q : Option I → Path} {p : Fin 44}
variable {B : ℕ}

def remaining (t B : ℕ) (w : Path) (a : I → Path) (q : Ranks I) :=
  avg (fun r => avg (fun c => avg (fun b => Masks.ind (tailAt t B w a q r b c))))

def stopped (s t B : ℕ) (w : Path) (a : I → Path) (q : Ranks I) :=
  if firstStop s t B w a q then remaining t B w a q else 0

theorem expansion (le : s ≤ 4*B) (top : 4*B ≤ 44)
    (w : Path) (a : I → Path) (q : Ranks I) :
    avg (required s B w a q) = ∑ t ∈ Icc s (4*B), stopped s t B w a q := by
  obtain ⟨t,ht,pick⟩ := firstIndex le w a q
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  rw [sum_eq_single_of_mem t ht]
  · rw [stopped,if_pos pick]
    unfold remaining required future
    refine congrArg avg (funext fun r => congrArg avg (funext fun c =>
      congrArg avg (funext fun b => ?_)))
    exact congrArg Masks.ind (propext (decomposeAt top lo hi pick))
  intro u hu ne
  obtain ⟨a1,a2⟩ := mem_Icc.mp hu
  exact if_neg fun p => ne (uniqueIndex a2 hi a1 lo p pick)
#print axioms expansion
end PartialWord
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
