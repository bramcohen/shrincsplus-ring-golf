import Uniform2754RimArithmeticDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Cap

set_option maxHeartbeats 1500000

/-- Integer contraction at a chosen total-degree bound. -/
def kernel (n : ℕ) (p : Pattern) (c f i : ℕ) : ℕ :=
  32400^(n-c-f) * (words.map fun z => z.2 * coeff p z.1 c f i).sum

def contract (n A : ℕ) (T : Moments) (p : Pattern) (v : Cut) (d c h : ℕ) : ℤ :=
  ((List.range (h+1)).map fun f =>
    (h.choose f : ℤ) *
      ((List.range (c+f+1)).map fun i =>
        (kernel n p c f i : ℤ) *
          ((List.range (h-f+1)).map fun j =>
            ((h-f).choose j : ℤ) * ((A : ℤ)-d)^(h-f-j) * T v i j).sum).sum).sum

def block (n : ℕ) (hs : List ℕ) (A : ℕ) (T : Moments) : Moments :=
  fun u c h => runSlots hs u fun p v d => contract n A T p v d c h

def guards (n : ℕ) : Moments := fun u c h =>
  (match c,h with
   | 0,0 | 0,1 => (0 : ℤ)
   | 1,0 => (singleCenter : ℤ)
   | c,h => sieve u c h) * 1020^(n-c-h)

def later (n : ℕ) := block n [5,4,3,2] 56 (guards n)
def numerator (n c h : ℕ) := block n [9,8,7,6] 179 (later n) (0,0) c h
def denominator (n h : ℕ) := (1020 * 32400^2 : ℕ)^(n+1) * 256^h

def project (n : ℕ) (T : Moments) : Moments :=
  fun u i j => if i+j ≤ n then T u i j else 0

private theorem through {α : Type} (L : List α) (g f : α → ℤ) (a : ℤ)
    (e : ∀ x ∈ L, g x = a * f x) : (L.map g).sum = a * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [e y (by simp),ih (fun x hx => e x (by simp [hx]))]

private theorem scale_contract (m n A : ℕ) (T U : Moments) (p : Pattern) (v : Cut)
    (d c h : ℕ) (s : ℤ) (hc : c+h ≤ n) (hn : n ≤ m)
    (eq : ∀ i j, i+j ≤ c+h → T v i j = s * U v i j) :
    contract m A T p v d c h = 32400^(m-n) * s * contract n A U p v d c h := by
  unfold contract
  apply through
  intro f hf
  have h₁ := List.mem_range.mp hf
  rw [mul_left_comm (32400^(m-n)*s)]
  apply congrArg ((h.choose f : ℤ) * ·)
  apply through
  intro i hi
  have h₂ := List.mem_range.mp hi
  have e : (kernel m p c f i : ℤ) = 32400^(m-n) * (kernel n p c f i : ℤ) := by
    unfold kernel
    rw [show m-c-f = m-n+(n-c-f) by omega,pow_add]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  rw [e,mul_assoc,mul_assoc,mul_left_comm s]
  apply congrArg ((32400:ℤ)^(m-n) * ·)
  apply congrArg ((kernel n p c f i : ℤ) * ·)
  apply through
  intro j hj
  have h₃ := List.mem_range.mp hj
  rw [eq i j (by omega),mul_left_comm]

private theorem scale_slots (hs : List ℕ) (u : Cut) (g : Pattern → Cut → ℕ → ℤ) (s : ℤ) :
    runSlots hs u (fun p v d => s * g p v d) = s * runSlots hs u g := by
  induction hs generalizing u g with
  | nil => rfl
  | cons H hs ih => simp only [runSlots,ih,slot_mul]

theorem scale_block (m n : ℕ) (hs : List ℕ) (A : ℕ) (T U : Moments) (u : Cut)
    (c h : ℕ) (s : ℤ) (hc : c+h ≤ n) (hn : n ≤ m)
    (eq : ∀ v i j, i+j ≤ c+h → T v i j = s * U v i j) :
    block m hs A T u c h = 32400^(m-n) * s * block n hs A U u c h := by
  unfold block
  rw [← scale_slots]
  apply congrArg
  funext p v d
  exact scale_contract m n A T U p v d c h s hc hn (eq v)

theorem block_congr (n : ℕ) (hs : List ℕ) (A : ℕ) (T U : Moments) (u : Cut)
    (c h : ℕ) (hc : c+h ≤ n)
    (eq : ∀ v i j, i+j ≤ c+h → T v i j = U v i j) :
    block n hs A T u c h = block n hs A U u c h := by
  simpa using scale_block n n hs A T U u c h 1 hc le_rfl (by simpa using eq)

theorem block_project (n : ℕ) (hs : List ℕ) (A : ℕ) (T : Moments) (u : Cut)
    (c h : ℕ) (hc : c+h ≤ n) :
    block n hs A (project n T) u c h = block n hs A T u c h := by
  apply block_congr _ _ _ _ _ _ _ _ hc
  intro v i j hij
  exact if_pos (hij.trans hc)

theorem guards_eq (n : ℕ) (u : Cut) (c h : ℕ) (hc : c+h ≤ n) (hn : n ≤ 78) :
    RimArithmetic.guards u c h = 1020^(78-n) * guards n u c h := by
  unfold RimArithmetic.guards guards
  rw [show 78-c-h = 78-n+(n-c-h) by omega,pow_add,mul_left_comm]
  cases c with
  | zero => cases h with
    | zero => rfl
    | succ h => cases h <;> rfl
  | succ c => cases c <;> cases h <;> rfl

theorem later_eq (n : ℕ) (u : Cut) (c h : ℕ) (hc : c+h ≤ n) (hn : n ≤ 78) :
    RimArithmetic.later u c h = 32400^(78-n) * 1020^(78-n) * later n u c h := by
  exact scale_block 78 n [5,4,3,2] 56 RimArithmetic.guards (guards n) u c h
    (1020^(78-n)) hc hn (fun v i j hij => guards_eq n v i j (hij.trans hc) hn)

theorem numerator_eq (n c h : ℕ) (hc : c+h ≤ n) (hn : n ≤ 78) :
    RimArithmetic.numerator c h = (1020 * 32400^2)^(78-n) * numerator n c h := by
  have e := scale_block 78 n [9,8,7,6] 179 RimArithmetic.later (later n) (0,0) c h
    (32400^(78-n) * 1020^(78-n)) hc hn
    (fun v i j hij => later_eq n v i j (hij.trans hc) hn)
  change RimArithmetic.numerator c h = _ * numerator n c h at e
  rw [e,mul_pow,←pow_mul,mul_comm 2,pow_mul]
  ring

theorem denominator_eq (n h : ℕ) (hn : n ≤ 78) :
    RimArithmetic.denominator h = (1020 * 32400^2)^(78-n) * denominator n h := by
  unfold RimArithmetic.denominator denominator
  rw [←mul_assoc,←pow_add,show 78-n+(n+1) = 79 by omega]

theorem transfer_eq (n c h : ℕ) (hc : c+h ≤ n) (hn : n ≤ 78) :
    transfer c h = (numerator n c h : ℚ) / denominator n h := by
  rw [transfer,numerator_eq n c h hc hn,denominator_eq n h hn]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by positivity)

theorem contract_congr (n A : ℕ) (T U : Moments) (p : Pattern) (v : Cut)
    (d c h : ℕ) (hc : c+h ≤ n) (eq : ∀ i j, i+j ≤ c+h → T v i j = U v i j) :
    contract n A T p v d c h = contract n A U p v d c h := by
  simpa using scale_contract n n A T U p v d c h 1 hc le_rfl (by simpa using eq)

#print axioms transfer_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Cap
