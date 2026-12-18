import Uniform2754SmallPacked
namespace Uniform2754.Small.Packed
open Alias29.Radix
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 50000

def limb (R x i : ℕ) := x / R^i % R
def read (R D N x i : ℕ) : ℚ := if i ≤ N then (limb R x (N-i) : ℚ) / D else 0

def check (R M N x p q T : ℕ) : Bool :=
  (List.range (N+1)).all fun w =>
    decide (limb R x w ≤ M ∧ 5^w*((p+q)^(N-w)*M) < R ∧
      limb R ((1+4*R)^w*((q+p*R)^(N-w)*x)) N * 100^w ≤
        q^(N-w)*T*111^w)

theorem checked {R M N x p q T D : ℕ} (hd : 0 < D) (hq : 0 < q)
    (e : check R M N x p q T = true) (w : ℕ) (hw : w ≤ N) :
    selected ((p:ℚ)/q) 4 N w (read R D N x) ≤ (T:ℚ)/D*(111/100)^w := by
  unfold check at e
  simp only [List.all_eq_true, List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff] at e
  have v : Valid R N 0 M D x (read R D N x) := by
    constructor
    · intro i hi
      rw [field]
      exact (e i hi).1
    intro i _ hi
    rw [read,if_pos (by omega),show N-(N-i)=i by omega,limb,field]
    field_simp
  have fit := (e w hw).2.1
  have h := iter (iter v p q (N-w) hq (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) fit))
    4 1 w (by decide) fit
  have cert := h.exactAt N (by omega) le_rfl
  simp only [Nat.sub_self, Nat.cast_ofNat,Nat.cast_one,div_one,one_pow,one_mul,field] at cert
  have test := (e w hw).2.2
  unfold limb at test
  have cap := (Nat.cast_le (α:=ℚ)).mpr test
  rw [selected_eq,div_pow]
  push_cast at cap cert
  rw [cert] at cap
  field_simp
  exact le_of_mul_le_mul_left (a:=((q:ℚ)^(N-w))) (by convert cap using 1 <;> ring) (by positivity)

#print axioms checked
end Uniform2754.Small.Packed
