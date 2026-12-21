import Uniform2754IncompleteD1ActionPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
  (m : Marks) (i next mode : ℕ) (a b : Bool)

def oldEnough (r : Row) (t : ℕ) (a : Bool) (d : ℕ) :=
  a || (if t < r.start then t else t - r.start) >= d

def secondSlots (r : Row) (s : State) (a b : Bool) :=
  s.slots r b - (a == b).toNat

def directPart :=
  if oldEnough r t a 9 then
    directCost price r t f s m next a (s.total r t a t 2049 (s.slots r a))
      (s.total r t a t 1024 (s.slots r a))
  else 0

def doublePart :=
  if oldEnough r t b 8 && secondSlots r s a b > 0 then
    (s.total r t a (t+1) 1024 (s.slots r a) : ℚ) / unit *
      ((s.total r t b (t+1) 1023 (secondSlots r s a b) : ℚ) / unit) *
      actionValue price r t f s m (doubleMove s next a b)
  else 0

def activationPart :=
  if s.slots r a = 0 then 0 else
    directPart price r t f s m next a +
      if i == s.center && oldEnough r t a 8 then
        (([false,true].map fun b => doublePart price r t f s m next a b).sum)
      else 0

theorem activationPrice :
    ((activate r t s i next (modeWeight s.pending (rebate r t s) mode) a).map
      (actionCost price r t f s m mode)).sum =
      activationPart price r t f s m i next a := by
  unfold activate activationPart directPart doublePart oldEnough secondSlots
  dsimp only
  generalize (if t < r.start then t else t - r.start) = age
  split
  · simp
  rw [List.map_append,List.sum_append]
  apply congrArg₂ (· + ·)
  · split
    · exact directPrice price r t f s m mode next a _ _
    simp
  · split
    · rw [sum_bind]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      split
      · rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        exact doublePrice price r t f s m mode next a b _ _
      simp
    simp

theorem activationSum :
    ((newActions r t s i mode).map (actionCost price r t f s m mode)).sum =
      if t == r.last then 0 else
        (([false,true].map fun a =>
          activationPart price r t f s m i (i+(mode == 2).toNat) a).sum) := by
  unfold newActions
  split
  · simp
  rw [sum_bind]
  exact congrArg List.sum (List.map_congr_left (fun a _ =>
    activationPrice price r t f s m i _ mode a))

#print axioms activationSum
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
