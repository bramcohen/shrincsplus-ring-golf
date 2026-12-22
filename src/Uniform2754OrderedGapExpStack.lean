import Uniform2754OrderedGapExpReuse
namespace Alias29.PairLite.Replay
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def appendWeight (a b j v : Nat) :=
  Nat.add v (Nat.shiftLeft
    (Book.rounded (Nat.mul (Nat.shiftRight v (Nat.mul 256 j)) a) (Nat.mul b (Nat.add j 1)))
    (Nat.mul 256 (Nat.add j 1)))

def stack (a b : Nat) :=
  Nat.rec (motive := fun _ => Nat) (2^124) (appendWeight a b)

def cachedStack (b n r : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) (Nat.add r 1) 0 (fun a => stack a b n)

theorem pack_next (T : ℕ → ℕ) (j : ℕ) :
    pack 256 T (j+1) = pack 256 T j + T j * (2^256)^j := by
  rw [pack_eq,pack_eq,Finset.sum_range_succ]

theorem pack_top (T : ℕ → ℕ) (h : ∀ j, T j < 2^256) (j : ℕ) :
    pack 256 T (j+1) >>> (256*j) = T j := by
  have bound (k : ℕ) : pack 256 T k < (2^256)^k := by
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      rw [pack_next,pow_succ' (2^256 : ℕ) k]
      have a := Nat.mul_le_mul_right ((2^256)^k) (Nat.succ_le_of_lt (h k))
      rw [Nat.succ_mul] at a
      rw [add_comm]
      exact lt_of_lt_of_le (Nat.add_lt_add_left ih _) a
  rw [pack_next,Nat.shiftRight_eq_div_pow,pow_mul,Nat.add_mul_div_right _ _
    (by positivity),Nat.div_eq_of_lt (bound j),zero_add]

theorem stack_eq (a b : ℕ) (fit : ∀ j, weights a b j < 2^256) (j : ℕ) :
    stack a b j = pack 256 (weights a b) (j+1) := by
  induction j with
  | zero => rw [pack_next]; simp [pack,weights,expRow,stack]
  | succ j ih =>
    change appendWeight a b j (stack a b j) = _
    rw [ih,pack_next _ (j+1)]
    change _ + (Book.rounded ((pack 256 (weights a b) (j+1) >>> (256*j))*a) (b*(j+1))
      <<< (256*(j+1))) = _
    rw [pack_top _ fit,Nat.shiftLeft_eq,pow_mul]
    rfl

theorem cached_eq (a b : ℕ) (fit : ∀ j, weights a b j < 2^256) (j : ℕ) :
    cachedStack b j a = pack 256 (weights a b) (j+1) :=
  stack_eq a b fit j

#print axioms cached_eq
end
end Alias29.PairLite.Replay
