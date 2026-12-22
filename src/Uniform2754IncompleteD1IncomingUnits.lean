import Uniform2754LatePrefixRationalForward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def initialUnits (r : Row) (assign : State → ℕ) (g : ℕ) :=
  ((List.range (r.lanes+1)).map fun k =>
    if assign ⟨k,k,false,0,0,{}⟩ = g then
      ceilDiv (2^256 * choose r.lanes k * (r.width-1)^(r.lanes-k)) (r.width^r.lanes)
    else 0).sum

theorem initialUnitsBound {r : Row} (hw : 0 < r.width) (assign : State → ℕ) (g : ℕ) :
    Frame.initialClassWeight r assign g ≤ (initialUnits r assign g : ℚ) / 2^256 := by
  unfold Frame.initialClassWeight initialUnits
  generalize List.range (r.lanes+1) = xs
  induction xs with
  | nil => simp
  | cons k xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    apply add_le_add _ ih
    split
    · exact initial_bound _ _ _ hw
    · simp

def units (price : Price) (r : Row) (t : ℕ) (s : State) (w : ℕ) (d : Transition) :=
  let x := updated t (s.reset r t) d.1 d.2
  if closing r t then
    ceilDiv (w * d.2.weight * price t (t == r.last) (x.active ++ x.retired)) (2^(d.2.shift+48))
  else ceilDiv (w * d.2.weight) (2^d.2.shift)

theorem unitsBound (price : Price) (r : Row) (t : ℕ) (s : State) (w : ℕ) (d : Transition) :
    (w:ℚ) * amount price r t (s.reset r t) d.1 d.2 ≤ units price r t s w d := by
  unfold units amount multiplier
  dsimp only
  rw [←mul_assoc,←mul_div_assoc,←Nat.cast_mul]
  split
  · exact emit_bound _ _ _
  · rw [mul_one,←Nat.cast_ofNat (R:=ℚ) (n:=2),←Nat.cast_pow]
    exact ceilDiv_bound _ (by positivity)

def sent (price : Price) (r : Row) (t : ℕ) (s : State) (w : ℕ) (assign : State → ℕ) (h : ℕ) :=
  ((expand r t s).map fun d =>
    if assign (target r t (s.reset r t) d.1 d.2) = h then units price r t s w d else 0).sum

theorem sentBound (price : Price) (r : Row) (t : ℕ) (s : State) (w : ℕ)
    (assign : State → ℕ) (h : ℕ) :
    (w:ℚ) * Frame.classWeight price r t s assign h ≤ sent price r t s w assign h := by
  unfold Frame.classWeight sent
  generalize expand r t s = xs
  induction xs with
  | nil => simp
  | cons d xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add,Nat.cast_add]
    apply add_le_add _ ih
    split
    · exact unitsBound _ _ _ _ _ _
    · simp

#print axioms initialUnitsBound
#print axioms sentBound
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
