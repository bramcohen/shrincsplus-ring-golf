import Uniform2754RimArithmeticDefSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1000000
namespace Pool
variable {α β : Type}
abbrev Hist (α : Type) := List (α × ℤ)

def eval (L : Hist α) (g : α → ℤ) := (L.map fun z => z.2 * g z.1).sum

def emit (x : α) : Hist α := [(x,1)]
def bind (L : Hist α) (k : α → Hist β) : Hist β :=
  L.flatMap fun z => (k z.1).map fun t => (t.1,z.2 * t.2)

theorem eval_nil (g : α → ℤ) : eval [] g = 0 := rfl
theorem eval_cons (z : α × ℤ) (L : Hist α) (g : α → ℤ) :
    eval (z::L) g = z.2 * g z.1 + eval L g := by
  simp [eval]
theorem eval_emit (x : α) (g : α → ℤ) : eval (emit x) g = g x := by
  simp [eval,emit]
theorem eval_append (L K : Hist α) (g : α → ℤ) :
    eval (L++K) g = eval L g + eval K g := by simp [eval]
theorem eval_bind (L : Hist α) (k : α → Hist β) (g : β → ℤ) :
    eval (bind L k) g = eval L (fun x => eval (k x) g) := by
  have e (w : ℤ) (xs : Hist β) :
      eval (xs.map fun z => (z.1,w*z.2)) g = w * eval xs g := by
    induction xs with
    | nil => simp [eval_nil]
    | cons z xs ih => simp only [List.map_cons,eval_cons,ih,mul_add,mul_assoc]
  induction L with
  | nil => rfl
  | cons z L ih =>
    unfold bind at *
    simp only [List.flatMap_cons,eval_append,e,ih,eval_cons]


def splitBy (f : α → Bool) : Hist α → Hist α × Hist α
  | [] => ([],[])
  | z::zs =>
    let p := splitBy f zs
    if f z.1 then (z::p.1,p.2) else (p.1,z::p.2)

theorem eval_splitBy (f : α → Bool) (L : Hist α) (g : α → ℤ) :
    eval (splitBy f L).1 g + eval (splitBy f L).2 g = eval L g := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rw [eval_cons,←ih,splitBy]
    cases f z.1 <;> simp only [Bool.false_eq_true,↓reduceIte,eval_cons] <;> ring

def radix (key : α → ℕ) : ℕ → Hist α → Hist α
  | 0,L => L
  | _+1,[] => []
  | _+1,[z] => [z]
  | n+1,a::b::L =>
    let p := splitBy (fun x => (key x / 2^n) % 2 == 0) (a::b::L)
    radix key n p.1 ++ radix key n p.2

theorem eval_radix (key : α → ℕ) (n : ℕ) (L : Hist α) (g : α → ℤ) :
    eval (radix key n L) g = eval L g := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    match L with
    | [] | [_] => rfl
    | _::_::_ => simp only [radix,eval_append,ih,eval_splitBy]

variable [DecidableEq α]
def collect (z : α × ℤ) : Hist α → Hist α
  | [] => if z.2 = 0 then [] else [z]
  | t::ts =>
    if z.1 = t.1 then
      if z.2 + t.2 = 0 then ts else (t.1,z.2+t.2)::ts
    else if z.2 = 0 then t::ts else z::t::ts

theorem eval_collect (z : α × ℤ) (L : Hist α) (g : α → ℤ) :
    eval (collect z L) g = z.2 * g z.1 + eval L g := by
  cases L with
  | nil =>
    simp only [collect]
    split <;> simp_all [eval]
  | cons t ts =>
    simp only [collect]
    split
    · rename_i h
      rw [h]
      split
      · rename_i k
        rw [eval_cons,← add_assoc,← add_mul,k,zero_mul,zero_add]
      · rw [eval_cons,eval_cons,add_mul,add_assoc]
    · split <;> simp_all [eval_cons]

/-- The key controls performance only. A collision cannot change the signed sum. -/
def compress (key : α → ℕ) (L : Hist α) : Hist α :=
  (radix key 25 L).foldr collect []

theorem eval_compress (key : α → ℕ) (L : Hist α) (g : α → ℤ) :
    eval (compress key L) g = eval L g := by
  have e (xs : Hist α) : eval (xs.foldr collect []) g = eval xs g := by
    induction xs with
    | nil => rfl
    | cons z xs ih => rw [List.foldr_cons,eval_collect,ih,eval_cons]
  unfold compress
  rw [e]
  exact eval_radix key 25 L g
end Pool
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
