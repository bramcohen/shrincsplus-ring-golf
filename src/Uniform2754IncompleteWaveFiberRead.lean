import Uniform2754IncompleteWaveFiber
import Uniform2754IncompleteWaveEndpointKey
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
variable {k : Fin 3} {B d m s : ℕ} {r x : Ticket} {a w : Role}

theorem fiberRead (hi : B+d+s+m ≤ 46)
    (head : snapshotRole k B d r x = appendBits a (readBits x (B+d+s) (46-(B+d+s))))
    (last : snapshotRole k B (d+s+m) r x = w) :
    fiberMenu a w.bits (endKey a) m w.offset.toNat (snapshotRole k B d r x) := by
  have h := congrArg Role.bits head
  change readBits x (B+d) (46-(B+d)) = a.bits ++ readBits x (B+d+s) (46-(B+d+s)) at h
  rw [show 46-(B+d)=s+(46-(B+d+s)) by omega,splitRead] at h
  have prefixEq := (List.append_cancel_right h).symm
  have off := congrArg Role.offset head
  have atStart := endKeyEq (a:=a) off prefixEq
  have good := digitsFiber atStart (congrArg Role.offset last)
  refine ⟨_,good,?_⟩
  have tail : w.bits = readBits x (B+d+s+m) (46-(B+d+s+m)) := by
    rw [←last]
    simp only [snapshotRole,Nat.add_assoc]
  rw [head,fiberRole,←digitsRead,tail,show B+(d+s) = B+d+s by omega]
  rw [show 46-(B+d+s)=m+(46-(B+d+s+m)) by omega,splitRead]

#print axioms fiberRead
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
