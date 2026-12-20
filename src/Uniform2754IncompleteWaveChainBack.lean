import Uniform2754IncompleteWaveTailPrice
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
variable {k : Fin 3} {B : ℕ}

theorem back28 (pay : Leg.OneBack k n 28) (later : Leg.OneBack k n 32) :
    ReturnBound k n 28 := by
  intro i bs w j own used late D obs
  rcases D.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · rw [empty,sum_empty]
    exact i.pointNN ..
  obtain ⟨_,⟨r,b,_,m,_⟩,_⟩ := obs v hv
  have tm := tailMatch m
  have last : j ∈ i.tailView.last.late := by
    obtain ⟨_,_,_,u⟩ := m
    rcases u with ⟨_,_,link,_⟩|⟨bad,_⟩
    · change j ∈ i.last.late
      rwa [link.late]
    omega
  obtain ⟨P,base,pick⟩ := laterPrice (bs:=bs.drop 4) (w:=w) later tm last
  let F := fun a z => ∃ r x, i.first.returns k 28 (bs ++ w.1.drop 8) j z r x ∧
    snapshotRole k 28 (i.first.delay j) r x = a
  suffices h : MassBound (i.Observed k 28 bs w j)
      (i.first.point 28 j * i.tailView.point 32 w j) by
    rw [tailPoint]
    exact h D obs
  apply massCover base (i.first.pointNN 28 j) F
  · rintro _ ⟨e,h,rfl⟩
    have target := (extTarget (by decide : 28 ≤ 32) h).1
    obtain ⟨s,c,a,ok,t,eq,stem,rfl⟩ := h
    have seen : i.realized k 28 bs w j s (c j) := ⟨c,a,ok,t,eq,stem,rfl⟩
    obtain ⟨z,hz,anchor⟩ := pick s (c j) (realizedTail seen)
    obtain ⟨_,_,_,u⟩ := ok
    rcases u with ⟨_,phy,_⟩|⟨bad,_⟩
    · exact ⟨z,hz,s,c j,⟨⟨c,phy,target.symm,rfl⟩,anchor.landing⟩,(if_pos own).symm⟩
    omega
  intro z _
  apply (pay i.first j used late (bs ++ w.1.drop 8) z).observations.restrict
  exact fun _ h => h.2

theorem bridgeOfLegs (branch : B = 28 ∨ B = 32) (later : Leg.OneBack k n 32)
    (first : B = 28 → Leg.OneBack k n 28) : BridgeBound k n B :=
  bridgeOfReturns branch (back32 later) (fun h => back28 (first h) later)

#print axioms bridgeOfLegs
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
