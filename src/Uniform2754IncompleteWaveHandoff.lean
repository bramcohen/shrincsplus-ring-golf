import Uniform2754IncompleteWaveNext
import Uniform2754IncompleteWaveWitness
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
open _root_.Uniform2754.IncompleteSlots (slotsOf)
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {B : ℕ} {u v : Stage n}

theorem liveHandoff (a : modelsAt k r b univ B u.x) (d : modelsAt k r b univ (B+4) v.x) :
    v.centers = u.survivors := by
  ext i
  simp only [Stage.centers,Stage.survivors,Stage.owners,Terminal.prior,Terminal.liveSet,
    Terminal.active,mem_filter,true_and]
  constructor
  · rintro ⟨m,t⟩
    have l := (handoff (a i m) (d i m)).trans t
    refine ⟨⟨m,?_⟩,l⟩
    intro e
    rw [e] at l
    contradiction
  rintro ⟨⟨m,_⟩,l⟩
  exact ⟨m,(handoff (a i m) (d i m)).symm.trans l⟩

theorem nextDisjoint (a : modelsAt k r b univ B u.x) (d : modelsAt k r b univ (B+4) v.x)
    (X : Finset (Fin n)) (old : earlier (Event.tapes k b) (Event.path k r) B (slotsOf u.M) X) :
    Disjoint (u.owners ∪ X) v.fresh := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨z,no⟩ := mem_sdiff.mp hj
  have m := mem_univ i
  rcases runCase (mem_filter.mp z).2 with init | ⟨j,e⟩
  · exact no (mem_filter.mpr ⟨m,rfl,init⟩)
  rcases mem_union.mp hi with act | repair
  · exact (mem_filter.mp act).2 (nextFresh (a i m) (d i m) e)
  obtain ⟨s,mem,l,short,x,hit,edge⟩ := old i repair
  simp [slotsOf] at mem
  have mark : Partial.markAt (Event.path k (b i)) (Event.path k r) (B+(s+1)-1) l x := by
    unfold Partial.markAt
    rw [Nat.sub_add_cancel (by omega : 1 ≤ B+(s+1))]
    exact hit
  exact afterMark (i:=s+1) (by omega) (by omega) mark short edge (d i m) e

#print axioms liveHandoff
#print axioms nextDisjoint
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
