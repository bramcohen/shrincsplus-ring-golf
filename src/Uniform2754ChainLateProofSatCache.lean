import Mathlib.Tactic

namespace Uniform2754.DirectKernel
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- Retain just the square of slots that the row product can reach.
The update uses two scalar products and shifts, even for long tails. -/
def addWeight (bits m a b w : ℕ) :=
  (w + (((a*w <<< bits) + b*w) <<< (bits*m))) &&& (2^(bits*(m*m))-1)

def pushCopies (bits m a b : ℕ) : ℕ → ℕ → ℕ
  | 0, w => w
  | n+1, w => addWeight bits m a b (pushCopies bits m a b n w)

def weights (bits m : ℕ) : List (Bool → ℕ) → ℕ
  | [] => 1 &&& (2^(bits*(m*m))-1)
  | r :: rs => addWeight bits m (r false) (r true) (weights bits m rs)

def rowFactor (bits m a b : ℕ) := 1+a*(2^bits)^(m+1)+b*(2^bits)^m

theorem addWeight_eq (bits m a b w : ℕ) :
    addWeight bits m a b w = rowFactor bits m a b * w % (2^bits)^(m*m) := by
  rw [addWeight,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
    pow_mul (2:ℕ) bits (m*m),pow_mul (2:ℕ) bits m,rowFactor,pow_succ]
  congr 1
  ring

theorem pushCopies_eq (bits m a b n w : ℕ) :
    pushCopies bits m a b n (w % (2^bits)^(m*m)) =
      (rowFactor bits m a b)^n * w % (2^bits)^(m*m) := by
  induction n with
  | zero => simp [pushCopies]
  | succ n ih =>
    rw [pushCopies,ih,addWeight_eq,Nat.mul_mod_mod,pow_succ',Nat.mul_assoc]

theorem weights_eq (bits m : ℕ) (L : List (Bool → ℕ)) :
    weights bits m L =
      (L.map (fun r => 1+r false*(2^bits)^(m+1)+r true*(2^bits)^m)).prod % (2^bits)^(m*m) := by
  induction L with
  | nil => rw [weights,Nat.and_two_pow_sub_one_eq_mod,pow_mul]; rfl
  | cons r rs ih =>
    rw [weights,addWeight_eq,ih,Nat.mul_mod_mod,List.map_cons,List.prod_cons,rowFactor]

theorem weights_replicate (bits m n : ℕ) (r : Bool → ℕ) (L : List (Bool → ℕ)) :
    weights bits m (List.replicate n r ++ L) =
      pushCopies bits m (r false) (r true) n (weights bits m L) := by
  induction n with
  | zero => simp [pushCopies]
  | succ n ih => rw [List.replicate_succ,List.cons_append,weights,ih,pushCopies]

#print axioms pushCopies_eq
#print axioms weights_eq
#print axioms weights_replicate
end Uniform2754.DirectKernel
