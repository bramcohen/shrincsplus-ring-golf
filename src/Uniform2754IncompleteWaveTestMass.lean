import Uniform2754IncompleteWaveCentralMass
import Uniform2754IncompleteWaveBandMass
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
namespace Test
variable {B M : ℕ} {k : Fin 3} {good : Bool} {t : Test}

def snap (k : Fin 3) (B : ℕ) (bs : List Bool) : Test → Role → Prop
  | .central i inner _ => CentralSnap k B 0 bs (B+i-1) inner
  | .band i inner d wt _ => BandSnap k B (if wt.e then 0 else 4) bs (B+i-1) inner d

theorem snapMass (stop : B ≤ 32) (rate : t.rated B M good) (bs : List Bool) :
    MassBound (t.snap k B bs) (t.point False : ℚ) := by
  cases t with
  | central i inner date =>
    obtain ⟨⟨lo,hi,_⟩,_⟩ := rate
    have h := centralMass (k:=k) (bs:=bs) (l:=0) (by omega : B ≤ B+i-1)
      (by omega) (by omega) inner
    cases inner <;> simpa [snap,point] using h
  | band i inner d wt m =>
    obtain ⟨⟨lo,hi,_⟩,low,b,le,rfl⟩ := rate
    have top : d ≤ 8 := le.trans (lastLe ..)
    have early : B+(if (bandWeight inner i (slotShape inner i (B+i) b).1
        (slotShape inner i (B+i) b).2.2 d).e then 0 else 4) ≤ B+i-1+d := by
      simp only [bandWeight,decide_eq_true_eq]
      split <;> omega
    have h := bandMass (k:=k) (bs:=bs) (inner:=inner) (d:=d)
      (by omega : B ≤ B+i-1) (by omega) early
    simpa [snap,point,bandWeight] using h

#print axioms snapMass
end Test
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
