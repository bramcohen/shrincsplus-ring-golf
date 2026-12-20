import Uniform2754IncompleteWaveMassCases
import Uniform2754IncompleteWaveMarkMass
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
variable {k : Fin 3} {B j l : ℕ} {bs : List Bool}

def CentralSnap (k : Fin 3) (B l : ℕ) (bs : List Bool) (j : ℕ)
    (inner : Bool) (a : Role) :=
  ∃ d ≤ inner.toNat, MarkSnap k B l bs j d inner.toNat (inner && decide (d = 0)) a

theorem centralMass (lo : B ≤ j) (hi : j+2 < 46) (early : B+l ≤ j+1) (inner : Bool) :
    MassBound (CentralSnap k B l bs j inner) (if inner then 1/2 + 1 else 1) := by
  cases inner
  · have h := markMass (k:=k) (bs:=bs) (y:=0) (d:=0) (l:=l) lo (by omega) early false
    apply h.restrict
    rintro a ⟨d,hd,m⟩
    have e : d = 0 := Nat.eq_zero_of_le_zero hd
    subst d
    exact m
  have h := markMass (k:=k) (bs:=bs) (y:=1) (d:=0) (l:=l) lo (by omega) early true
  have g := markMass (k:=k) (bs:=bs) (y:=1) (d:=1) (l:=l) lo (by omega) (by omega) false
  apply (massUnion h g).restrict
  rintro a ⟨d,hd,m⟩
  change d ≤ 1 at hd
  interval_cases d
  · exact Or.inl m
  exact Or.inr m

#print axioms centralMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
