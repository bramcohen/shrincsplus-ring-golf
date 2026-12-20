import Uniform2754IncompleteWaveRewind
import Uniform2754IncompleteTerminalContactHead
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {B i j : ℕ} {r x : Ticket} {bs : List Bool} {u : Run}

theorem snapArrival (lj : B ≤ j) (hj : j < 44) (eq : bs = readBits r B (46-B))
    (hit : (Reentry.event (Event.path k x) (Event.path k r) j).arrival = true) :
    snapshotRole k B (j-B) r x =
      activation B bs j (Reentry.event (Event.path k x) (Event.path k r) j)
        (readBits x (j+1) (45-j)) := by
  let y := (Event.path k r).site j
  let c := (Event.path k r).dir j
  let s := (Event.path k r).site B
  let a := Reentry.event (Event.path k x) (Event.path k r) j
  have u : ((Event.path k x).site j,Event.turn x j) = requirement y c a := forced hit
  have cur : (normal s B j ((Event.path k x).site j),Event.turn x j) =
      requirement (normal s B j y) c a := by
    have e := congrArg (fun t : Site × Bool => (normal s B j t.1,t.2)) u
    change a.arrival = true at hit
    cases tag : a <;> rw [tag] at hit e <;> simp [Event.arrival,requirement,normalSource] at hit e ⊢
    all_goals exact e
  have g := targetTracks k r (B:=B) (by omega)
  have l : B+(origin (readBits r B (46-B))).lag ≤ j := lj
  rw [activation,eq,g.pos l (by omega),g.dir l (by omega)]
  change snapshotRole k B (j-B) r x =
    ⟨j-B,((requirement (normal s B j y) c a).1.val : ℤ),
      (requirement (normal s B j y) c a).2 :: _⟩
  rw [←cur]
  simp only [snapshotRole,Nat.add_sub_of_le lj,show 46-j=45-j+1 by omega,readBits,
    normal,AnyCut.siteAt,s,Geometry.orient,Bool.false_eq_true,if_false]
  congr 1
  omega

theorem snapSlot (hi : B+4 ≤ 44) (eq : bs = readBits r B (46-B))
    (m : Models (Event.path k x) (Event.path k r) B u) (h : slotOf u = some i) :
    snapshotRole k B i r x =
      activation B bs (B+i) (u.atSlot i) (readBits x (B+i+1) (45-(B+i))) := by
  have l := slotSmall m.1 h
  have a : (Reentry.event (Event.path k x) (Event.path k r) (B+i)).arrival = true :=
    ((boundary m).2.2 i l).mp h
  have e := snapArrival (by omega : B ≤ B+i) (by omega) eq a
  rw [Nat.add_sub_cancel_left] at e
  rw [←m.2 i l]
  exact e

#print axioms snapSlot
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
