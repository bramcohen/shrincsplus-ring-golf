import Uniform2754IncompleteWaveConflict
import Uniform2754IncompleteTerminalOrdinarySets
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
open Terminal Partial
variable {a w : Path} {B j : ℕ} {u v : Run}

theorem nextFresh (m : Models a w B u) (n : Models a w (B+4) v)
    (e : slotOf v = some j) : u = .dark := by
  have hj := slotSmall n.1 e
  have used := ((boundary n).2.2 j hj).mp e
  rw [slot,show B+4+j=B+(4+j) by omega] at used
  have later : AliasSite (a.site (B+(4+j))) (w.site (B+(4+j))) := usedAlias _ _ ((arrivalEq ..).mp used)
  by_contra act
  rcases runCase act with init | ⟨i,eq⟩
  · exact noCenterAlias (a:=a) (w:=w) ((boundary m).1.mp init) (by omega : 4+j ≤ 9) later
  have hi := slotSmall m.1 eq
  have old := ((boundary m).2.2 i hi).mp eq
  rw [slot] at old
  have first := usedAlias _ _ ((arrivalEq ..).mp old)
  rw [show B+(4+j) = B+i+1+(4+j-i-1) by omega] at later
  have far := farAlias (a:=a) (w:=w) (t:=B+i) (n:=4+j-i-1) first later
  omega

theorem afterMark {i d : ℕ} {x : ℤ} (lo : 1 ≤ i) (hi : i ≤ 4)
    (m : markAt a w (B+i-1) d x) (short : d ≤ 8) (edge : x < size d ∨ d = 0 ∧ i < 4)
    (n : Models a w (B+4) v) (e : slotOf v = some j) : False := by
  have hj := slotSmall n.1 e
  have used := ((boundary n).2.2 j hj).mp e
  rw [slot,show B+4+j = B+i-1+1+(4+j-i) by omega,arrivalEq] at used
  have dist := returnUsed m short used
  omega

#print axioms nextFresh
#print axioms afterMark
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
