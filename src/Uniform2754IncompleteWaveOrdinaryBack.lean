import Uniform2754IncompleteWaveExit
import Uniform2754IncompleteWaveFiberRead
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
variable {k : Fin 3} {B : ℕ} {u : Run} {bs : List Bool} {v : Role}

def RunReturn (k : Fin 3) (B : ℕ) (bs : List Bool) (u : Run) (v a : Role) :=
  ∃ r x, bs = readBits r B (46-B) ∧ Models (Event.path k x) (Event.path k r) B u ∧
    Landing k (B+4) r x v ∧ snapshotRole k B 0 r x = a

theorem ordinaryBack (hi : B+4 ≤ 44) (used : u ≠ .dark) (gone : survives u = false) :
    MassBound (RunReturn k B bs u v) (bitCost u * (1/512) * roleMass v) := by
  let d := (slotOf u).getD 0
  let H := runHead B bs B u
  let m := B+4+v.lag-endPos B u
  let T := reframe B (B+4) bs v
  have cost : roleMass H = bitCost u := by
    simp only [H,roleMass,headSize,bitCost,one_div,inv_pow]
  intro D h
  rcases D.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · rw [empty,sum_empty]
    unfold bitCost roleMass
    positivity
  obtain ⟨r,x,_,model,land,_⟩ := h a ha
  obtain ⟨bound,near⟩ := exitNear model used gone
  have gap := nine bound near land
  have enough : 9 ≤ m := by unfold m; omega
  have time : B+d+spent u+m = B+4+v.lag := by
    change endPos B u + m = _
    exact Nat.add_sub_of_le (by omega)
  have tail : d+spent u+m = B+4-B+v.lag := by omega
  rw [←cost]
  suffices g : MassBound (RunReturn k B bs u v) (roleMass H * (1/512) * roleMass v) from g D h
  apply padCover (k:=k) (B:=B) (d:=0) (fiberPrice H v (endKey H) m T.offset.toNat enough)
  rintro _ ⟨s,y,eq,p,hit,rfl⟩
  have le := hit.2.1
  refine ⟨snapshotRole k B d s y,?_,?_,s,y,rfl,?_⟩
  · have last := reframeEq (by omega : B ≤ B+4) eq hit.1
    rw [←tail] at last
    exact fiberRead (s:=spent u) (by omega) (snapHead hi eq p used) last
  · simp only [snapshotRole,tsub_zero]
    omega
  simp [snapshotRole]

#print axioms ordinaryBack
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
