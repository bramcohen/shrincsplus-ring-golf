import Uniform2754RimArithmeticEndLag
import Uniform2754RimArithmeticEndBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Pool
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
section
section
/-- The full selection mask determines the center contribution. A primary
contribution additionally needs just one available side or target slot. -/
abbrev EventKey := List Bool × ℕ × List Bool × Bool

def events (full : List Bool) : ℕ → Pattern → Hist EventKey
  | _, [] => []
  | n, s::p =>
      (if s.2.1 then emit (full,n,bits (s::p),true) else []) ++
      (if s.2.2 then emit (full,n,bits (s::p),false) else []) ++ events full (n+1) p

def eventCost (L : Hist Pattern) :=
  bind L (fun p => events (bits p) 0 p)

def lagHist : Hist Pattern :=
  bind (signedBits 4) (fun s => emit (lag s))

private def eventKey (z : EventKey) := (8 * maskKey z.1 + z.2.1)*2 + z.2.2.2.toNat

/-- Counts for lagged availability are exactly twice the signed cost counts. -/
theorem events_checked :
    compress eventKey (eventCost lagHist) =
    compress eventKey (eventCost costPatterns ++ eventCost costPatterns) := by decide +kernel

#print axioms events_checked
end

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
end

private def Response (f : Pattern → ℕ) : Prop :=
  eval lagHist (fun p => (f p : ℤ)) = 2 * eval costPatterns (fun p => (f p : ℤ))

private theorem resp_zero : Response (fun _ => 0) := by
  have z (L : Hist Pattern) : eval L (fun _ => 0) = 0 := by
    induction L with
    | nil => rfl
    | cons z L ih => rw [eval_cons,ih,mul_zero,zero_add]
  simp only [Response,Nat.cast_zero,z,mul_zero]

private theorem resp_mul (n : ℕ) {f : Pattern → ℕ} (hf : Response f) :
    Response (fun p => n * f p) := by
  unfold Response at *
  simp only [Nat.cast_mul,eval_left,hf]
  ring

private theorem resp_sum {α : Type} (L : List α) (g : α → Pattern → ℕ)
    (h : ∀ t, Response (g t)) :
    Response (fun p => (L.map fun t => g t p).sum) := by
  induction L with
  | nil => exact resp_zero
  | cons z L ih =>
    have hz := h z
    unfold Response at *
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,eval_add,hz,ih,mul_add]

private theorem respX (g : List Bool → ℕ) (t : Word) :
    Response (fun p => g (bits p) * x 0 p t) := by
  have h (p : Pattern) := (eval_primary (fun b => (g b:ℤ)) t (bits p) 0 p).1
  have e := events_eval (fun z => (g z.1:ℤ) * eventX t z)
  simp only [h] at e
  simp only [Response,Nat.cast_mul]
  exact e

private theorem respY (g : List Bool → ℕ) (t : Word) :
    Response (fun p => g (bits p) * y 0 p t) := by
  have h (p : Pattern) := (eval_primary (fun b => (g b:ℤ)) t (bits p) 0 p).2
  have e := events_eval (fun z => (g z.1:ℤ) * eventY t z)
  simp only [h] at e
  simp only [Response,Nat.cast_mul]
  exact e

private theorem respFactor (g : List Bool → ℕ) (t : Word) (j : ℕ) :
    Response (fun p => g (bits p) *
      (Nat.choose 1 j * x 0 p t ^ (1-j) * y 0 p t ^ j)) := by
  match j with
  | 0 => simpa only [Nat.choose_zero_right,Nat.sub_zero,pow_one,pow_zero,one_mul,mul_one]
      using respX g t
  | 1 => simpa only [Nat.choose_self,Nat.sub_self,pow_one,pow_zero,one_mul] using respY g t
  | n+2 =>
    simp only [Nat.choose_eq_zero_of_lt (show 1 < n+2 by omega),zero_mul,mul_zero]
    exact resp_zero

private theorem coeffResponse (t : Word) (c i : ℕ) :
    Response (fun p => coeff p t c 1 i) := by
  unfold coeff
  apply resp_sum (List.range (i+1)) (fun k p =>
    (c.choose k * a p t ^ (c-k) * b p t ^ k) *
    (Nat.choose 1 (i-k) * x 0 p t ^ (1-(i-k)) * y 0 p t ^ (i-k)))
  intro k
  have e := respFactor (fun s =>
    c.choose k * a (blank s) t ^ (c-k) * b (blank s) t ^ k) t (i-k)
  simp only [a,b,exits,lose,depart_bits,clear_bits] at e ⊢
  exact e

theorem lagSum (c i : ℕ) :
    selections 4 (fun s => (kernel (lag s) c 1 i : ℤ)) =
      2 * eval costPatterns (fun p => (kernel p c 1 i : ℤ)) := by
  have h : Response (fun p => kernel p c 1 i) := by
    unfold kernel
    apply resp_mul
    apply resp_sum words (fun z p => z.2 * coeff p z.1 c 1 i)
    intro z
    exact resp_mul _ (coeffResponse z.1 c i)
  unfold Response lagHist at h
  simp only [eval_bind,eval_emit,eval_signedBits] at h
  exact h

#print axioms lagSum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
