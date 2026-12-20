import Uniform2754IncompleteWaveRepeat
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
variable {i : Itinerary n} {k : Fin 3} {bs : List Bool} {w : Shape n} {r : Ticket} {b : Bucket n}

def tailView (i : Itinerary n) : Itinerary n := ⟨i.last,i.last,i.x,i.y⟩

theorem tailPoint (i : Itinerary n) (w : Shape n) (j : Fin n) :
    i.point 28 w j = i.first.point 28 j * i.tailView.point 32 w j := by
  simp [point,tailView,endSet,mul_assoc]

theorem tailMatch {B : ℕ} (m : i.matched k B r b) : i.tailView.matched k 32 r b := by
  obtain ⟨a,c⟩ := closed m
  exact ⟨a,c.one,c.two,.inr ⟨rfl,rfl,c.fin⟩⟩

theorem tailObservation {j : Fin n} {a : Ending n} (own : j ∈ i.tailView.own)
    (m : i.matched k 28 r b) (c : i.Closed k r b a) (eq : a.e = w)
    (stem : readBits r 28 (44-28) = bs) :
    i.tailView.Observed k 32 (bs.drop 4) w j
      (snapshotRole k 32 (if j ∈ i.last.late then 4 else 0) r (b j)) := by
  have turns : readBits r 32 (44-32) = bs.drop 4 := by
    rw [←stem,show 44-28=4+(44-32) by decide,splitRead]
    symm
    simpa only [(readBitsOk ..).1] using List.drop_left
      (l₁ := readBits r 28 4) (l₂ := readBits r 32 (44-32))
  refine ⟨_,⟨r,b,a,tailMatch m,⟨c.fin,c.one,c.two⟩,eq,turns,rfl⟩,?_⟩
  exact if_pos own

#print axioms tailObservation
#print axioms tailPoint
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
