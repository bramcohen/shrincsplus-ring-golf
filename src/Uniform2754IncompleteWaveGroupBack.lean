import Uniform2754IncompleteWaveMarkStrip
import Uniform2754IncompleteWaveMarkBack
import Uniform2754IncompleteWaveStripMem
import Uniform2754IncompleteWaveStripBound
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
variable {k : Fin 3} {B j d g N : ℕ} {bs : List Bool} {L : ℤ} {v : Role}

def GroupBack (k : Fin 3) (B : ℕ) (bs : List Bool) (j d : ℕ) (L : ℤ) (N : ℕ)
    (v a : Role) := ∃ y, L ≤ y ∧ y < L+N ∧ MarkBack k B bs j d y v a

theorem groupBackMass (lo : B ≤ j) (time : j+1+g = B+4) (le : d ≤ g+v.lag) :
    MassBound (GroupBack k B bs j d L N v) (stripPrice N (g+v.lag-d) * roleMass v) := by
  let base := markBase B bs j d L N
  let w := reframe B (B+4) bs v
  apply (stripMass base N (j+1-B+d) (g+v.lag-d) w).restrict
  rintro _ ⟨y,l,h,r,x,eq,m,land,rfl⟩
  have last := land.2.1
  apply stripMem (by omega)
  · obtain ⟨z,hz⟩ := markStrip B bs j d l h
    refine ⟨z,?_⟩
    rw [snapMark lo (by omega) eq m]
    exact hz
  rw [show j+1-B+d+(g+v.lag-d) = B+4-B+v.lag by omega]
  exact reframeEq (by omega) eq land.1

theorem singleBackMass (lo : B ≤ j) (time : j+1+g = B+4) (le : d+9 ≤ g+v.lag)
    (y : ℤ) :
    MassBound (MarkBack k B bs j d y v) ((1/512) * roleMass v) := by
  intro D mem
  have fee := groupBackMass (k:=k) (bs:=bs) (v:=v) (d:=d) (L:=y) (N:=1)
    lo time (by omega)
  refine le_trans (fee D (fun a ha => ⟨y,le_rfl,by omega,mem a ha⟩)) ?_
  exact mul_le_mul_of_nonneg_right (oneStrip (by omega)) (by unfold roleMass; positivity)

#print axioms groupBackMass
#print axioms singleBackMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
