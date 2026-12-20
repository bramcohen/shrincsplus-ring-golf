import Uniform2754IncompleteTerminalRunRole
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
variable {bs : List Bool} {w i : ℕ} {x : Ticket} {v : Role} {u : Run}

theorem slotRole (lo : 36 ≤ B) (hw : B ≤ w) (hi : w+4 ≤ 44)
    (eq : bs = readBits r B (46-B)) (z : contact k B r x v)
    (m : Models (Event.path k x) (Event.path k r) w u) (h : slotOf u = some i) :
    v = activation B bs (w+i) (u.atSlot i) (readBits x (w+i+1) (45-(w+i))) := by
  have l := slotSmall m.1 h
  have a : (Reentry.event (Event.path k x) (Event.path k r) (w+i)).arrival = true :=
    ((boundary m).2.2 i l).mp h
  have e := arrive lo (by omega : B ≤ w+i) (by omega) z eq a
  rw [←m.2 i l]
  exact e

theorem contactHead (lo : 36 ≤ B) (hw : B ≤ w) (hi : w+4 ≤ 44)
    (eq : bs = readBits r B (46-B)) (z : contact k B r x v)
    (m : Models (Event.path k x) (Event.path k r) w u)
    (used : u ≠ .dark) (paid : starts u = true → w = B) :
    v = appendBits (runHead B bs w u) (suffixBits w u x) := by
  cases u with
  | dark => contradiction
  | initial d =>
    have e := paid rfl
    subst w
    have atB : (face k B r).atSite 0 ((Event.path k x).site (B+0)) 0 := by
      rw [Nat.add_zero,(boundary m).1.mp rfl]
      exact (face k B r).zeroSite
    have c := exactRole lo z (by omega : B+0 ≤ 45) (Or.inl ⟨rfl,rfl⟩) atB
    rw [Nat.add_zero,initialTail le_rfl hi eq m] at c
    exact c
  | joins i d =>
    have e := slotRole (i:=i) lo hw hi eq z m rfl
    rw [joinTail hw hi eq m] at e
    simpa only [Run.atSlot,lt_self_iff_false,if_false,if_true,runHead,activation,
      appendBits,List.cons_append] using e
  | visit i =>
    have e := slotRole (i:=i) lo hw hi eq z m rfl
    rw [show 45-(w+i)=46-(w+i+1) by omega] at e
    simpa only [Run.atSlot,if_true,runHead,activation,appendBits,List.cons_append,
      List.nil_append,suffixBits,endPos,slotOf,Option.getD,spent] using e
  | send i =>
    have e := slotRole (i:=i) lo hw hi eq z m rfl
    rw [show 45-(w+i)=46-(w+i+1) by omega] at e
    simpa only [Run.atSlot,if_true,runHead,activation,appendBits,List.cons_append,
      List.nil_append,suffixBits,endPos,slotOf,Option.getD,spent] using e

#print axioms contactHead
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
