import Uniform2754IncompleteWaveTailView
import Uniform2754IncompleteWaveSurvivor
import Uniform2754IncompleteWaveMassCases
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
namespace Itinerary
variable {i : Itinerary n} {k : Fin 3} {bs : List Bool} {j : Fin n}
variable {w : Shape n} {r : Ticket} {b : Bucket n}

theorem firstSurvivor (tail : RoleBound k n 32) (m : i.matched k 28 r b)
    (own : j ∈ i.own) (hit : j ∈ i.first.c.I) :
    MassBound (i.Observed k 28 bs w j) (i.point 28 w j) := by
  have used := hit
  rw [i.first.live,Stage.survivors,Terminal.liveSet,mem_filter] at used
  have gone := disjoint_left.mp i.first.c.unpaid hit
  have early : j ∉ i.late := disjoint_left.mp (i.valid m).2.2 (Leg.earlyOwner used.1)
  have next : j ∈ i.last.early := by
    obtain ⟨_,_,_,u⟩ := m
    rcases u with ⟨_,_,links,_⟩|⟨bad,_⟩
    · exact mem_union_left _ (show j ∈ i.last.u.centers by rw [links.centers]; exact hit)
    omega
  have nextOwn : j ∈ i.tailView.own := mem_union_left _ next
  have base : MassBound (i.tailView.Observed k 32 (bs.drop 4) w j)
      (i.tailView.point 32 w j) := tail _ _ _ _ nextOwn
  let turns := bs ++ w.1.drop 8
  rw [tailPoint,Leg.ordinaryPoint used.1 gone]
  apply massCover base (by unfold bitCost; positivity)
    (fun a v => SurvSnap k 28 turns (i.first.u.x j).1 v a)
  · rintro _ ⟨e,z,rfl⟩
    have target := (extTarget (by decide : 28 ≤ 32) z).1
    obtain ⟨s,c,a,h,closedA,eq,stem,rfl⟩ := z
    have later := tailObservation nextOwn h closedA eq stem
    obtain ⟨_,_,_,u⟩ := h
    rcases u with ⟨_,phy,_,fin⟩|⟨bad,_⟩
    · rw [if_neg (disjoint_left.mp (i.last.disjoint fin.physical.valid) next)] at later
      refine ⟨_,later,s,c j,target.symm,phy.seen.model j (mem_univ _),rfl,?_⟩
      simp only [snapshot,if_pos own,if_neg early]
    omega
  intro v _
  apply (survivorMass (k:=k) (bs:=turns) (w:=v) (by decide : 28+4 ≤ 44) used.2).restrict
  exact fun _ h => h.2

#print axioms firstSurvivor
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
