import HeavyDigitLanes2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

def encode (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + B * encode B k (fun i => f (i+1))

theorem digit_encode {B : ℕ} (pos : 0 < B) (k : ℕ) (f : ℕ → ℕ)
    (h : ∀ i < k, f i < B) (i : ℕ) :
    digit B (encode B k f) i = if i < k then f i else 0 := by
  induction k generalizing i f with
  | zero => simp [encode,digit]
  | succ k ih =>
    have lo := h 0 (by omega)
    cases i with
    | zero =>
      simp only [digit,encode,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt lo,Nat.zero_lt_succ,if_true]
    | succ i =>
      rw [digit,encode,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt lo,zero_add]
      simpa only [digit,Nat.succ_lt_succ_iff] using
        ih (fun j => f (j+1)) (fun j hj => h (j+1) (by omega)) i

def flat (w : ℕ) (M : ℕ → ℕ → ℕ) (i : ℕ) := M (w-1-i/w) (w-1-i%w)
def table (B w : ℕ) (M : ℕ → ℕ → ℕ) := encode B (w*w) (flat w M)

theorem table_digit {B w u : ℕ} {M : ℕ → ℕ → ℕ}
    (pos : u < B) (bound : ∀ c r, M c r ≤ u) (i : ℕ) :
    digit B (table B w M) i = if i < w*w then flat w M i else 0 :=
  digit_encode (by omega) _ _ (fun _ _ => (bound _ _).trans_lt pos) _

theorem table_bound {B u : ℕ} (w : ℕ) {M : ℕ → ℕ → ℕ}
    (pos : u < B) (bound : ∀ c r, M c r ≤ u) : Bounded B (table B w M) u := by
  intro i
  rw [table_digit pos bound]
  split
  · exact bound _ _
  · exact Nat.zero_le _

theorem table_rep {B w u D : ℕ} {M : ℕ → ℕ → ℕ} {F : ℕ → ℕ → ℚ}
    (pos : u < B) (bound : ∀ c r, M c r ≤ u)
    (agree : ∀ c r, c+r < w → (M c r : ℚ) = D * F c r) :
    Represents B w D (table B w M) F := by
  intro c r h
  have i := Nat.mul_le_mul_left w (show w-1-c+1 ≤ w by omega)
  rw [Nat.mul_succ] at i
  have low : w-1-r < w := by omega
  have hw : 0 < w := by omega
  rw [table_digit pos bound,if_pos (show index w c r < w*w by unfold index; omega),
    flat,index,add_comm (w*(w-1-c)),Nat.add_mul_div_left _ _ hw,
    Nat.div_eq_of_lt low,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
    show w-1-(w-1-c)=c by omega,show w-1-(w-1-r)=r by omega]
  exact agree c r h

#print axioms digit_encode
#print axioms table_digit
#print axioms table_bound
#print axioms table_rep
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
