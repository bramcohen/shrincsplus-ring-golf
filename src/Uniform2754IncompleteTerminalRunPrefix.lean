import Uniform2754IncompleteTerminalHandoff
import Uniform2754IncompleteTerminalTail
import Uniform2754IncompleteTerminalChoices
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

def runHead (B : ℕ) (bs : List Bool) (w : ℕ) : Run → Role
  | .initial d => initial (livePrefix B bs w 0 d)
  | .joins i d => activation B bs (w+i) .enter (livePrefix B bs w (i+1) d)
  | .visit i => activation B bs (w+i) .visit []
  | .send i => activation B bs (w+i) .send []
  | .dark => initial []

def endPos (w : ℕ) (u : Run) := w + (slotOf u).getD 0 + spent u

def suffixBits (w : ℕ) (u : Run) (x : Ticket) :=
  readBits x (endPos w u) (46-endPos w u)

def appendBits (v : Role) (l : List Bool) : Role := ⟨v.lag,v.offset,v.bits ++ l⟩

theorem headSize (B : ℕ) (bs : List Bool) (w : ℕ) (u : Run) :
    (runHead B bs w u).bits.length = spent u := by
  cases u <;> simp [runHead,spent,initial,activation,livePrefix]

theorem headLag (bs : List Bool) (lo : B ≤ w) (u : Run) :
    (runHead B bs w u).lag = lagAt (w-B) u := by
  have add (i : ℕ) : w+i-B = w-B+i := by omega
  cases u <;> simp [runHead,lagAt,slotOf,initial,activation,add]

theorem endPosLive (h : u.valid) (l : survives u = true) : endPos w u = w+4 := by
  cases u <;> simp only [Run.valid,survives,decide_eq_true_eq] at h l <;>
    try contradiction
  all_goals subst_vars; simp [endPos,slotOf,spent,liveLen] <;> omega

#print axioms headSize
#print axioms headLag
#print axioms endPosLive
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
