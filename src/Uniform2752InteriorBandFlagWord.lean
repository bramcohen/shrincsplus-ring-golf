/-! Exact radix sums for up to eight flag fields. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates.Word
set_option autoImplicit false

def radix : Nat := 281474976710656

def encode : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, v => v 0 + radix * encode n (fun i => v (i+1))

def read (z f : Nat) := Nat.mod (Nat.shiftRight z (Nat.mul f 48)) radix

theorem read_eq (n : Nat) (v : Nat → Nat) (h : ∀ i < n, v i < radix)
    (f : Nat) (hf : f < n) : read (encode n v) f = v f := by
  have e (z j : Nat) : read z j = z / radix^j % radix := by
    change (z >>> (j*48)) % radix = _
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm j,Nat.pow_mul]
    rfl
  have pos : 0 < radix := by decide
  induction n generalizing f v with
  | zero => omega
  | succ n ih =>
    have lo := h 0 (by omega)
    cases f with
    | zero => rw [e,encode,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]
    | succ f =>
      rw [e,encode,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt lo,Nat.zero_add,← e]
      exact ih (fun i => v (i+1)) (fun i hi => h _ (by omega)) f (by omega)

theorem plus (n : Nat) (u v : Nat → Nat) :
    encode n u + encode n v = encode n (fun i => u i + v i) := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [encode,encode,encode,← ih,Nat.mul_add]
    omega

theorem times (n a : Nat) (u : Nat → Nat) :
    a * encode n u = encode n (fun i => a * u i) := by
  induction n generalizing u with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,encode,Nat.mul_add,← ih]
    ac_rfl

theorem minus (n : Nat) (u v : Nat → Nat) (h : ∀ i, v i ≤ u i) :
    encode n u - encode n v = encode n (fun i => u i - v i) := by
  have e := plus n (fun i => u i - v i) v
  simp only [Nat.sub_add_cancel (h _)] at e
  exact Nat.sub_eq_of_eq_add e.symm

#print axioms read_eq
#print axioms plus
#print axioms times
#print axioms minus
end Uniform2752InteriorBandRates.Word
