import Uniform2754IncompleteWavePathPoint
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
variable {k : Fin 3} {B C : ℕ} {r x : Ticket} {bs : List Bool} {w : Role}

def reframe (B C : ℕ) (bs : List Bool) (w : Role) : Role :=
  ⟨C-B+w.lag,(w.offset + size w.lag * (loc B (origin bs) C).val) % 2049,w.bits⟩

theorem reframeMass (B C : ℕ) (bs : List Bool) (w : Role) :
    roleMass (reframe B C bs w) = roleMass w := rfl

theorem reframeEq (lo : B ≤ C) (eq : bs = readBits r B (46-B))
    (seen : tracks k ((Event.path k r).site C) C w x) :
    snapshotRole k B (C-B+w.lag) r x = reframe B C bs w := by
  have len := seen.1
  have hi : C ≤ 46 := by omega
  have pos := (targetTracks k r (B:=B) (by omega)).pos
    (t:=C) (by simp [origin,lo]) hi
  rw [←eq] at pos
  have shift : Geometry.same ((loc B (origin bs) C).val : ℤ)
      (((Event.path k r).site C).val - size (C-B)*((Event.path k r).site B).val) := by
    rw [pos]
    simp only [Geometry.same,normal,AnyCut.siteAt]
    omega
  have scaled : Geometry.same (size w.lag * (loc B (origin bs) C).val)
      (size w.lag * (((Event.path k r).site C).val -
        size (C-B)*((Event.path k r).site B).val)) := by
    unfold Geometry.same at *
    rw [Int.mul_emod,shift,←Int.mul_emod]
  rw [mul_sub,←mul_assoc,mul_comm (size w.lag) (size (C-B)),←size_add] at scaled
  have off := seen.2.1
  simp only [FrameOf.atSite,Geometry.orient,Bool.false_eq_true,if_false,Geometry.same] at off
  have bits := turnUnique (show (readBits x (C+w.lag) (46-(C+w.lag))).length = w.bits.length by
    rw [(readBitsOk ..).1]; omega) (readBitsOk ..).2 seen.2.2
  simp only [snapshotRole,reframe,show B+(C-B+w.lag)=C+w.lag by omega,bits,
    Geometry.orient,Bool.false_eq_true,if_false]
  unfold Geometry.same at scaled
  congr 1
  omega

#print axioms reframeEq
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
