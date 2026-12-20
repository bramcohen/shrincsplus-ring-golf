import Uniform2754IncompleteWaveNine
import Alias29ContactsBits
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
variable {k : Fin 3} {B d : ℕ} {r x : Ticket}

def digitsAt (x : Ticket) (t m : ℕ) : Bits m := fun i => Event.turn x (t+i.val)

theorem snapDigits (k : Fin 3) (B d : ℕ) (r x : Ticket) (m : ℕ) :
    Geometry.same (size m * (snapshotRole k B d r x).offset +
      (encode m (digitsAt x (B+d) m) : ℤ)) (snapshotRole k B (d+m) r x).offset := by
  induction m with
  | zero => simp [Geometry.same,size,encode]
  | succ m ih =>
    have prev : (fun i : Fin m => digitsAt x (B+d) (m+1) i.castSucc) =
        digitsAt x (B+d) m := rfl
    have last : digitsAt x (B+d) (m+1) (Fin.last m) = Event.turn x (B+(d+m)) := by
      simp [digitsAt,Nat.add_assoc]
    rw [encode,prev,last,size_succ,Int.mul_assoc,←Nat.add_assoc d m 1,snapshotStep]
    unfold Geometry.same at *
    push_cast
    omega

theorem digitsRead (x : Ticket) (t m : ℕ) :
    readBits x t m = List.ofFn (digitsAt x t m) := readFn x t m

#print axioms snapDigits
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
