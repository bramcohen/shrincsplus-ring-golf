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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {bs : List Bool} {x : Ticket} {v : Role} {u y : Run}

def combined (bs : List Bool) (u y : Run) :=
  appendBits (runHead 36 bs 36 u) (runHead 36 bs 40 y).bits

theorem appendAppend (a : Role) (l t : List Bool) :
    appendBits (appendBits a l) t = appendBits a (l ++ t) := by
  simp [appendBits,List.append_assoc]

theorem combinedSize (bs : List Bool) (u y : Run) :
    (combined bs u y).bits.length = spent u + spent y := by
  simp [combined,appendBits,headSize]

theorem combinedRole (eq : bs = readBits r 36 (46-36)) (z : contact k 36 r x v)
    (a : Models (Event.path k x) (Event.path k r) 36 u)
    (d : Models (Event.path k x) (Event.path k r) 40 y)
    (live : survives u = true) :
    v = appendBits (combined bs u y) (suffixBits 40 y x) := by
  have used : u ≠ .dark := by rintro rfl; contradiction
  have head := contactHead le_rfl le_rfl (by decide) eq z a used (fun _ => rfl)
  have init := (handoff a d).symm.trans live
  have e : ∃ j, y = .initial j := by
    cases y <;> try contradiction
    exact ⟨_,rfl⟩
  obtain ⟨j,rfl⟩ := e
  rw [suffixBits,endPosLive a.1 live,show 36+4=40 by decide,
    initialTail (by decide) (by decide) eq d] at head
  rw [combined,appendAppend]
  exact head

theorem combinedFinal (eq : bs = readBits r 36 (46-36)) (z : contact k 36 r x v)
    (a : Models (Event.path k x) (Event.path k r) 36 u)
    (d : Models (Event.path k x) (Event.path k r) 40 y)
    (live : survives u = true) (last : survives y = true) :
    v = appendBits (combined bs u y) (readBits x 44 2) := by
  rw [combinedRole eq z a d live,suffixBits,endPosLive d.1 last]

#print axioms combinedRole
#print axioms combinedFinal
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
