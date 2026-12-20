import Uniform2754IncompleteTerminalRun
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
namespace Terminal
variable {x y : Path} {u v : Run} {B : ℕ}

theorem handoff (a : Models x y B u) (b : Models x y (B+4) v) :
    survives u = starts v := by
  apply Bool.eq_iff_iff.mpr
  exact (boundary a).2.1.trans (boundary b).1.symm

theorem slotSmall {j : ℕ} (h : u.valid) (m : slotOf u = some j) : j < 4 := by
  cases u <;> simp [Run.valid,slotOf] at h m <;> omega

theorem oneSlot (a : Models x y 36 u) (b : Models x y 40 v) {i j : ℕ}
    (l : slotOf u = some i) (r : slotOf v = some j) : False := by
  have hi := slotSmall a.1 l
  have hj := slotSmall b.1 r
  have c := ((boundary a).2.2 i hi).mp l
  have d := ((boundary b).2.2 j hj).mp r
  rw [slot,show 40+j=36+(4+j) by omega] at d
  have eq := Partial.EndWord.onlyArrival (by omega : i < 8) (by omega : 4+j < 8) c d
  omega

theorem priorCenter (a : Models x y 36 u) (b : Models x y 40 v)
    (c : starts u = true) : slotOf v = none := by
  cases e : slotOf v with
  | none => rfl
  | some j =>
    have hj := slotSmall b.1 e
    have d := ((boundary b).2.2 j hj).mp e
    rw [slot,show 40+j=36+(4+j) by omega] at d
    have q := Partial.EndWord.paidCenter ((boundary a).1.mp c) (by omega : 4+j < 8)
    exact (Bool.noConfusion (q.symm.trans d))

#print axioms handoff
#print axioms oneSlot
#print axioms priorCenter
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
