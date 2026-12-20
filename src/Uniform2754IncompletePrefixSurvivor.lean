import Uniform2754IncompletePrefixRoutePairs
import Uniform2754IncompletePrefixFinalSpots
import Uniform2754IncompleteEdges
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

theorem survivor (d : ↥(catalog j k L q)) :
    (finalSpots (outline (plan d))).Perm
      (GapEdges.survivors (d.val.marks.map Cover.forget) (GapEdges.seen d.val.marks)) := by
  have ok := regularMarks d
  have nd : (plain d).old.Nodup := by
    simp [Source.old,Uniform2754.HighSource.names,List.nodup_dedup]
  have distinct : ((plain d).old.map (lastSpot d)).Nodup := by
    refine nd.map_on ?_
    intro a ha b hb eq
    have l := latestSpec d.val.marks ha
    have r := latestSpec d.val.marks hb
    have same := List.inj_on_of_nodup_map ok.nd l.1 r.1 eq
    exact l.2.1.symm.trans ((congrArg Cover.Mark.key same).trans r.2.1)
  have sub : (plain d).old.map (lastSpot d) ⊆
      GapEdges.survivors (d.val.marks.map Cover.forget) (GapEdges.seen d.val.marks) := by
    rw [←GapEdges.retainedMap]
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨_,ok.lastKept ha,rfl⟩
  obtain ⟨l,perm,le⟩ := List.subperm_iff.mp (distinct.subperm sub)
  rw [finalSpotsEq,le.eq_of_length (by
    rw [perm.length_eq,List.length_map,ok.lastLength]
    exact (nameLength d.val.marks).symm)]
  exact perm

#print axioms survivor
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
