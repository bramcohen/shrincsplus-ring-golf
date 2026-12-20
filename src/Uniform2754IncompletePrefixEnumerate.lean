import Uniform2754IncompletePrefixMatches
import Uniform2754IncompletePrefixRoutePairs
import Uniform2754IncompletePrefixOutlineCover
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

open OrbitLimits
namespace Stem.Layout
local instance : DecidableEq Outline := Classical.decEq _

def built (y : ℤ) (ab : List Spot × List Spot) (s : Finset Spot) : Outline :=
  ⟨y,ab.1.length,returnCode (ab.1++ab.2) s⟩

def enumerate (q L : ℕ) : Finset Outline :=
  (Icc (0:ℤ) (2048-L)).biUnion fun y =>
    (routePairs q L y).biUnion fun ab =>
      (returnSets q (ab.1++ab.2)).image (built y ab)

theorem covered (j : Fin 44) (k : Fin 3) (L q : ℕ) : Covers j k L q (enumerate q L) := by
  intro d
  have sp := (fitsSample d).split
  have m : d.val.start ∈ Icc (0:ℤ) (2048-L) :=
    mem_Icc.mpr ⟨sp.start,le_sub_iff_add_le.mpr sp.bound⟩
  refine mem_biUnion.mpr ⟨d.val.start,m,mem_biUnion.mpr ⟨_,pairMem d,
    mem_image.mpr ⟨GapEdges.seen d.val.marks,?_,?_⟩⟩⟩
  · have ok := seenMem (regularMarks d)
    rw [marks,List.map_append] at ok
    exact ok
  have eq := returnCodeEq (regularMarks d)
  rw [marks,List.map_append] at eq
  simp only [built,List.length_map,←eq,outline,plan,marks]

#print axioms covered
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
