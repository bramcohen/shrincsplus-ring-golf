import Uniform2754IncompleteD1ModeCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
  (m : Marks) (i mode : ℕ)

def servesAt (s : State) (mode : ℕ) := s.pending && mode == 0

def idleTest (r : Row) (t : ℕ) (s : State) (i mode : ℕ) :=
  if t == r.last || (!servesAt s mode && i == s.center) then Check.old else Check.skip

def idleAllowed (r : Row) (t : ℕ) (s : State) (mode : ℕ) :=
  t == r.last || servesAt s mode || s.center != 0

def idleAction (r : Row) (t : ℕ) (s : State) (i mode : ℕ) : Move :=
  ⟨i + (mode == 2).toNat,false,0,s.pending,idleTest r t s i mode,
    modeWeight s.pending (rebate r t s) mode,s.center+2,false⟩

def newActions (r : Row) (t : ℕ) (s : State) (i mode : ℕ) :=
  if t == r.last then [] else
    [false,true].flatMap (activate r t s i (i+(mode == 2).toNat)
      (modeWeight s.pending (rebate r t s) mode))

theorem actionList :
    moves r t s i 1 mode =
      (if idleAllowed r t s mode then [idleAction r t s i mode] else []) ++
        newActions r t s i mode := by
  unfold moves newActions idleAllowed idleAction idleTest servesAt modeWeight
  dsimp only
  rw [Nat.one_mul]
  cases h : s.pending <;> simp only [Bool.true_and,if_true,Bool.false_eq_true,if_false]
  all_goals split <;> simp_all only [List.append_nil]

def actionCost (mode : ℕ) (v : Move) :=
  (2:ℚ)^s.center * reward price r t f s m v * 4 / modeWeight s.pending (rebate r t s) mode

def actionValue (v : Move) :=
  multiplier price r t s m v * f (target r t s m v)

theorem idleCost :
    actionCost price r t f s m mode (idleAction r t s i mode) =
      actionValue price r t f s m (idleAction r t s i mode) := by
  unfold actionCost reward amount actionValue
  simp only [idleAction,pow_add]
  have h := (modePositive s.pending (rebate r t s) mode).ne'
  field_simp
  ring

theorem actionSum (split : Marks) (a : ℕ)
    (marks : m = {split with retired := split.retired ++ s.marks.retired})
    (count : i = a + m.active.length)
    (last : t = r.last → i = s.center) :
    modeCost price r t f s split a mode =
      (if idleAllowed r t s mode then actionValue price r t f s m (idleAction r t s i mode)
       else 0) +
      ((newActions r t s i mode).map (actionCost price r t f s m mode)).sum := by
  have valid : (t == r.last && i != s.center) = false := by
    by_cases h : t = r.last
    · simp [h,last h]
    simp [h]
  unfold modeCost
  have eq : i = a + split.active.length := by rw [count,marks]
  dsimp only
  rw [←eq,valid,if_neg (by decide : ¬false = true),←marks]
  have linear (l : List Move) :
      2^s.center * (l.map (reward price r t f s m)).sum * 4 /
        (modeWeight s.pending (rebate r t s) mode : ℚ) =
        (l.map (actionCost price r t f s m mode)).sum := by
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.map_cons,List.sum_cons,mul_add,add_mul,add_div,ih]
      rfl
  rw [linear,actionList,List.map_append,List.sum_append]
  split <;> simp [idleCost]

#print axioms actionSum
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
