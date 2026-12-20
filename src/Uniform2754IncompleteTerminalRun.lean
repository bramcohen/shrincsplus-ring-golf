import Uniform2754IncompleteTerminalLive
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
def starts : Run → Bool
  | .initial _ => true
  | _ => false

def survives : Run → Bool
  | .initial d | .joins _ d => decide (d = 4)
  | _ => false

def slotOf : Run → Option ℕ
  | .joins i _ | .visit i | .send i => some i
  | _ => none

variable {u : Run} {w : ℕ} {x y : Path}

theorem firstSlot (u : Run) : (u.atSlot 0).central = starts u := by
  cases u <;> simp only [Run.atSlot,starts] <;> (try split_ifs) <;> first | rfl | omega

theorem lastSlot (h : u.valid) : (u.atSlot 3).live = survives u := by
  cases u <;> simp only [Run.valid] at h <;> simp only [Run.atSlot,survives] <;>
    (try split_ifs) <;> simp_all [Event.live] <;> omega

theorem activationSlot (u : Run) (i : ℕ) :
    (u.atSlot i).arrival = true ↔ slotOf u = some i := by
  cases u <;> simp only [Run.atSlot,slotOf] <;>
    (try split_ifs) <;> simp_all [Event.arrival] <;> omega

theorem boundary (m : Models x y w u) :
    (starts u = true ↔ x.site w = y.site w) ∧
    (survives u = true ↔ x.site (w+4) = y.site (w+4)) ∧
    ∀ i < 4, slotOf u = some i ↔ (slot x y w i).arrival = true := by
  constructor
  · rw [←firstSlot,←m.2 0 (by decide)]
    exact sameCenter x y w 0
  constructor
  · rw [←lastSlot m.1,←m.2 3 (by decide),carry,sameCenter]
  intro i hi
  rw [m.2 i hi,activationSlot]

#print axioms boundary
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
