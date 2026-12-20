import Uniform2754IncompleteWaveMaskTags
import Uniform2754IncompleteWaveFirstFour
import Uniform2754IncompleteWaveJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal

def latePool (v : Stage n) (y : Slip n) (tail : Finset (Fin n)) :=
  y.part false ∪ (tail \ (v.owners ∪ y.names))

theorem latePoolFree {v : Stage n} {y : Slip n} {B : ℕ} {pen : ℚ≥0}
    (m : y ∈ v.choices B pen) (tail : Finset (Fin n)) :
    Disjoint (v.owners ∪ y.part true) (latePool v y tail) := by
  obtain ⟨free,ok⟩ := v.free m
  apply disjoint_union_right.mpr
  refine ⟨disjoint_union_left.mpr ⟨?_,Slip.apartParts ok⟩,?_⟩
  · exact disjoint_left.mpr fun a h j => mem_compl.mp (free (y.subNames false j)) h
  exact disjoint_sdiff.mono_left (union_subset_union (Subset.refl _) (y.subNames true))

def slipHandoff {k : Fin 3} {r : Ticket} {b : Bucket n} {B : ℕ} {u v : Stage n}
    {z y : Slip n} {p q : ℚ≥0}
    (a : modelsAt k r b univ B u.x) (d : modelsAt k r b univ (B+4) v.x)
    (one : z ∈ u.choices B p) (two : y ∈ v.choices (B+4) q)
    (s : u.matched (Event.tapes k b) (Event.path k r) B z)
    (t : v.matched (Event.tapes k b) (Event.path k r) (B+4) y)
    (tail : Finset (Fin n)) : Transfer n :=
  joinStages a d z.names (u.free one).1 s.2 (y.part true) (latePool v y tail)
    (fun _ m => Slip.first (v.tags two) t.1 m) (latePoolFree two tail)

#print axioms slipHandoff
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
