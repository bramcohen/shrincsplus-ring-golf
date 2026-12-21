import Uniform2754CarrierPlane

/-! Binary offsets avoid materializing a new power of the stride for
each destination in a packed day-28 product. -/
namespace Uniform2754.CarrierDerivative.SecondMenu
noncomputable section

def place (N stride : ℕ) (f : ℕ → ℕ) := total (fun i => f i <<< (stride*i)) N

theorem place_eq (N stride : ℕ) (f : ℕ → ℕ) :
    place N stride f = stretch N (2^stride) f := by
  simp only [place,stretch,Nat.shiftLeft_eq,pow_mul]

def binary (H N B stride : ℕ) : List SecondMenu → ℕ
  | [] => 0
  | r::rs => place N stride (fun v => r.menu.run v (B*512)) *
      place N stride (r.base H B) + binary H N B stride rs

theorem binary_eq (H N B stride : ℕ) (rs : List SecondMenu) :
    binary H N B stride rs = compute H N B (2^stride) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [binary,place_eq,place_eq,ih,compute]

def extract (stride x b : ℕ) := (x >>> (stride*b)) &&& (2^stride-1)

theorem binary_bound {H N d L b n : ℕ} (rs : List SecondMenu) (q : ℕ → ℕ)
    (hb : b < N) (inner : compute H N 1 1 rs < 2^d)
    (outer : compute H N (2^d) 1 rs < (2^d)^L)
    (paid : columnCheck H (2^d) n (extract (d*L) (binary H N (2^d) (d*L) rs) b) q = true)
    (y : ℕ) (hy : y < n) (le : y ≤ H) : cost H b y rs ≤ q y := by
  rw [extract,binary_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    pow_mul 2 (d*L) b,pow_mul 2 d L] at paid
  exact plane_bound rs q hb inner outer paid y hy le

#print axioms binary_bound
end
end Uniform2754.CarrierDerivative.SecondMenu
