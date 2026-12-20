import Uniform2754IncompleteWaveRunMass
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
variable {k : Fin 3} {B j d : ℕ} {r x : Ticket} {bs : List Bool} {y : ℤ}

def markHead (B : ℕ) (bs : List Bool) (j d : ℕ) (y : ℤ) : Role :=
  ⟨j+1-B+d,(1024+Terminal.offset (!(turnAt B (origin bs) j)) d (sibling B bs j).val y) % 2049,[]⟩

theorem snapMark (lo : B ≤ j) (hi : j < 46) (eq : bs = readBits r B (46-B))
    (m : Partial.markAt (Event.path k x) (Event.path k r) j d y) :
    snapshotRole k B (j+1-B+d) r x =
      appendBits (markHead B bs j d y) (readBits x (j+1+d) (46-(j+1+d))) := by
  have shift : Geometry.same (size (j+1-B)*((Event.path k r).site B).val +
      (sibling B bs j).val) (Sibling (Event.path k r) j).val := by
    rw [brother (k:=k) lo hi eq]
    simp only [Geometry.same,normal,AnyCut.siteAt]
    omega
  have q := translate (s:=(Event.path k r).site B) (u:=Sibling (Event.path k r) j)
    (p:=(Event.path k x).site (j+1+d)) (rev:= !((Event.path k r).dir j)) shift m.2.2
  have tr := targetTracks k r (B:=B) (by omega)
  have dir : turnAt B (origin bs) j = (Event.path k r).dir j := by
    rw [eq]
    exact tr.dir lo hi
  simp only [snapshotRole,show B+(j+1-B+d) = j+1+d by omega,appendBits,
    markHead,List.nil_append,dir]
  exact congrArg (fun o => Role.mk (j+1-B+d) o (readBits x (j+1+d) (46-(j+1+d)))) q

#print axioms snapMark
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
