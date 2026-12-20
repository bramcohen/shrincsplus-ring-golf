import Uniform2754IncompleteWaveBandBack
import Uniform2754IncompleteWaveCentralBack
import Uniform2754IncompleteWaveBackPrice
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
namespace Test
variable {B M : ℕ} {k : Fin 3} {good : Bool} {t : Test}

def back (k : Fin 3) (B : ℕ) (bs : List Bool) (v : Role) : Test → Role → Prop
  | .central i inner _ => CentralBack k B bs (B+i-1) inner v
  | .band i inner d _ _ => BandBack k B bs (B+i-1) inner d v

theorem backMass (stop : B ≤ 32) (rate : t.rated B M good) (bs : List Bool) (v : Role) :
    MassBound (t.back k B bs v) ((t.point True : ℚ) * roleMass v) := by
  cases t with
  | central i inner date =>
    obtain ⟨⟨lo,hi,_,opt⟩,rfl⟩ := rate
    have h := centralBackMass (k:=k) (v:=v) (bs:=bs) (inner:=inner) (g:=4-i)
      (by omega : B ≤ B+i-1) (by omega) (fun e => by have := (opt e).2; omega) (by omega)
    simpa only [back,show B+i-1+1=B+i by omega,Nat.add_sub_cancel_left] using h
  | band i inner d wt m =>
    obtain ⟨⟨lo,hi,_⟩,low,p,le,rfl⟩ := rate
    have top : d ≤ 8 := le.trans (lastLe ..)
    intro D h
    refine le_trans (bandBackMass (k:=k) (bs:=bs) (v:=v) (g:=4-i)
      (by omega : B ≤ B+i-1) (by omega) low top D h) ?_
    apply mul_le_mul_of_nonneg_right _ (by unfold roleMass; positivity)
    simpa only [point,if_true] using backPrice inner B i p d

#print axioms backMass
end Test
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
