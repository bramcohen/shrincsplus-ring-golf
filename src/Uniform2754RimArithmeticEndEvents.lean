import Uniform2754RimArithmeticEndEventCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Pool
set_option maxHeartbeats 450000
set_option maxRecDepth 20000

theorem events_eval (g : EventKey → ℤ) :
    eval lagHist (fun p => eval (events (bits p) 0 p) g) =
      2 * eval costPatterns (fun p => eval (events (bits p) 0 p) g) := by
  have e := congrArg (fun L => eval L g) events_checked
  simp only [eval_compress,eventCost,eval_append,eval_bind] at e
  rw [two_mul]
  exact e

def eventX (t : Word) (z : EventKey) : ℤ :=
  let i := z.2.1
  match blank z.2.2.1 with
  | [] => 0
  | s::p => if z.2.2.2 then (8 * lose i [s] t + (if s.1 then 0 else 16200) : ℕ)
      else (16200 + 2^i * exits (i+1) p t : ℕ)

def eventY (t : Word) (z : EventKey) : ℤ :=
  let i := z.2.1
  match blank z.2.2.1 with
  | [] => 0
  | _::p => if z.2.2.2 then 0 else (2^i * lose (i+1) p t : ℕ)

private theorem lose_bits (i : ℕ) (p : Pattern) (t : Word) :
    lose i (blank (bits p)) t = lose i p t := by simp only [lose,clear_bits]

private theorem exits_bits (i : ℕ) (p : Pattern) (t : Word) :
    exits i (blank (bits p)) t = exits i p t := by simp only [exits,depart_bits]

private theorem singleton_bits (i : ℕ) (s : Sym) (t : Word) :
    lose i [(s.1,false,false)] t = lose i [s] t := lose_bits i [s] t

private theorem blank_cons (s : Sym) (p : Pattern) :
    blank (bits (s::p)) = (s.1,false,false)::blank (bits p) := rfl

theorem eval_primary (f : List Bool → ℤ) (t : Word) (full : List Bool)
    (n : ℕ) (p : Pattern) :
    eval (events full n p) (fun z => f z.1 * eventX t z) = f full * x n p t ∧
    eval (events full n p) (fun z => f z.1 * eventY t z) = f full * y n p t := by
  induction p generalizing n with
  | nil => simp [events,x,y,eval_nil]
  | cons s p ih =>
    simp only [events,eval_append,(ih (n+1)).1,(ih (n+1)).2,x,y]
    cases h : s.2.1 <;> cases v : s.2.2 <;>
      simp only [Bool.false_eq_true,↓reduceIte,eval_emit,eval_nil,eventX,eventY,
        blank_cons,singleton_bits n s t,lose_bits,exits_bits, Nat.cast_add,
        mul_add,zero_add,add_zero,mul_zero,and_self]

#print axioms eval_primary
#print axioms events_checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
