import Uniform2754IncompleteTerminalRunPrefix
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open _root_.Uniform2754.IncompleteWord (liveLen)
variable {bs : List Bool} {w : ℕ} {x : Ticket} {v : Role} {u : Run}

theorem initialTail {d : ℕ} (lo : B ≤ w) (hi : w+4 ≤ 44)
    (eq : bs = readBits r B (46-B))
    (m : Models (Event.path k x) (Event.path k r) w (.initial d)) :
    readBits x w (46-w) = livePrefix B bs w 0 d ++ suffixBits w (.initial d) x := by
  exact liveTail lo hi eq (Nat.zero_le d) m.1 (fun i _ h => m.2 i h)

theorem joinTail {i d : ℕ} (lo : B ≤ w) (hi : w+4 ≤ 44)
    (eq : bs = readBits r B (46-B))
    (m : Models (Event.path k x) (Event.path k r) w (.joins i d)) :
    readBits x (w+i+1) (45-(w+i)) =
      livePrefix B bs w (i+1) d ++ suffixBits w (.joins i d) x := by
  have valid : i < d ∧ d ≤ 4 := m.1
  have a := liveTail (k:=k) (x:=x) lo hi eq (show i+1 ≤ d by omega) valid.2
    (fun j l hj => by
      rw [m.2 j hj]
      simp only [Run.atSlot,if_neg (show ¬j < i by omega),if_neg (show j ≠ i by omega)])
  have e : endPos w (.joins i d) = w+(i+1)+liveLen (i+1) d := by
    simp only [endPos,slotOf,Option.getD,spent]
    omega
  rw [suffixBits,e,show 45-(w+i)=46-(w+i+1) by omega,Nat.add_assoc w i 1]
  exact a

#print axioms initialTail
#print axioms joinTail
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
