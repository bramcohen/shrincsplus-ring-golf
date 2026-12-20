import Uniform2754IncompleteTerminalAlphabet
import Uniform2754IncompleteEndWord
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
open _root_.Uniform2754.IncompleteLaw (cmpMask)
open Partial.EndWord

def entry (v : Tuple4) (j : ℕ) := if j = 0 then v.1 else if j = 1 then v.2.1
  else if j = 2 then v.2.2.1 else v.2.2.2

theorem cmpBit (a b : Tuple4) {j : ℕ} (hj : j < 4) :
    (cmpMask a b).testBit j = decide (entry b j < entry a j) := by
  have bits : ∀ u v w z : Bool, ∀ i : Fin 4,
      ((if u then 1 else 0) + (if v then 2 else 0) + (if w then 4 else 0) +
        (if z then 8 else 0) : ℕ).testBit i.val =
        (if i.val = 0 then u else if i.val = 1 then v else if i.val = 2 then w else z) := by
    decide +kernel
  have e := bits (decide (b.1 < a.1)) (decide (b.2.1 < a.2.1))
    (decide (b.2.2.1 < a.2.2.1)) (decide (b.2.2.2 < a.2.2.2)) ⟨j,hj⟩
  interval_cases j <;> simpa [entry,cmpMask] using e

theorem bidFail (e : Event) (x y : ℕ) :
    fails e (decide (y < x)) = false ↔ x < e.bid x y := by
  cases e <;> simp [fails, Event.bid]

theorem directBid (k : Fin 3) (r x : Ticket) (j : ℕ) :
    directBit k r x j ↔ Event.digits r j <
      (Reentry.event (Event.path k x) (Event.path k r) j).bid (Event.digits r j) (Event.digits x j) := by
  rw [Reentry.event,bidEq]
  change ((∃ _ : Unit, (Event.path k x).site (j+1) = Sibling (Event.path k r) j) ∨
    (∃ _ : Unit, step ((Event.path k x).site j) (!((Event.path k x).dir j)) =
      Sibling (Event.path k r) j ∧ Event.digits r j ≤ Event.digits x j)) ↔ _
  rw [(Event.path k x).follows]
  simp only [Sibling,exists_const]
  split_ifs <;> simp_all

theorem unpackDigit (a i j : ℕ) (h : j < 4) :
    entry (unpack a i) j = _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word a i) j := by
  interval_cases j <;> rfl

def physicalMask (b : ℕ) (r x : Ticket) :=
  let v := fun y : Ticket => (Paths.splitRanks y.2).1
  if h : b < 11 then
    cmpMask (unpack (Paths.lookup b) (v r ⟨b,h⟩).val) (unpack (Paths.lookup b) (v x ⟨b,h⟩).val)
  else 0

theorem maskHit (k : Fin 3) (r x : Ticket) {b j : ℕ} (hb : b < 11) (hj : j < 4) :
    fails (slot (Event.path k x) (Event.path k r) (4*b) j)
      ((physicalMask b r x).testBit j) = false ↔ directBit k r x (4*b+j) := by
  have h : (4*b+j)/4 = (⟨b,hb⟩ : Fin 11).val := by dsimp;omega
  rw [directBid]
  simp only [physicalMask,dif_pos hb,cmpBit _ _ hj,unpackDigit _ _ _ hj,bidFail,
    Event.digits,Paths.ordinaryAt _ _ _ h,Paths.digitAt,show (4*b+j)%4 = j by omega,slot]

#print axioms maskHit
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
