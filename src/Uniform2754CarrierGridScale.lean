import Uniform2754CarrierGridSum

/-! An exact comparison of packed nonnegative fractions. Each side
has a common multiplier. The left side and the difference separately
occupy less than half a digit. -/
namespace Uniform2754.CarrierGrid
open Finset Alias29.Radix
set_option maxHeartbeats 1500000

theorem unpack_mul {R : ℕ} (a x i : ℕ)
    (room : ∀ j ≤ i, a * unpack R x j < R) :
    unpack R (a*x) i = a * unpack R x i := by
  simpa using unpack_sum (R:=R) (range a) (fun _ => x) i (by simpa using room)

theorem unpack_add {R x y : ℕ} (i : ℕ)
    (room : ∀ j ≤ i, unpack R x j + unpack R y j < R) :
    unpack R (x+y) i = unpack R x i + unpack R y i := by
  simpa [Fin.sum_univ_two] using
    unpack_sum (R:=R) (univ : Finset (Fin 2)) ![x,y] i (by simpa [Fin.sum_univ_two] using room)

def low (b m n x : ℕ) : Bool := x &&& mask (2^b) m n == x

theorem low_bound {b m n x : ℕ} (h : m < 2^b) (ok : low b m n x = true)
    (i : ℕ) (hi : i < n) : unpack (2^b) x i ≤ m :=
  unpack_low h (beq_iff_eq.mp ok) i hi

def compareScaled (b n a c mx my x y : ℕ) : Bool :=
  low (b+1) mx n x && low (b+1) my n y &&
  decide (a*x ≤ c*y) && low (b+1) (2^b-1) n (c*y-a*x)

private theorem room_of_low {b n a x m L : ℕ} (ha : 0 < a) (hL : L < 2^b)
    (hm : a*m ≤ L) (ok : low b m n x = true) (i : ℕ) (hi : i < n) :
    a * unpack (2^b) x i ≤ L := by
  have small := (Nat.le_mul_of_pos_left m ha).trans_lt (hm.trans_lt hL)
  exact (Nat.mul_le_mul_left a (low_bound small ok i hi)).trans hm

theorem compareScaled_le {b n a c mx my x y : ℕ} (ha : 0 < a) (hc : 0 < c)
    (lx : a*mx ≤ 2^b-1) (ly : c*my ≤ 2^(b+1)-1)
    (ok : compareScaled b n a c mx my x y = true) (i : ℕ) (hi : i < n) :
    a * unpack (2^(b+1)) x i ≤ c * unpack (2^(b+1)) y i := by
  simp only [compareScaled,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx,hy⟩,le⟩,hd⟩ := ok
  have p : 0 < 2^b := by positivity
  have e : 2^(b+1) = 2^b+2^b := by rw [pow_succ,Nat.mul_two]
  have rx := room_of_low ha (by omega : 2^b-1 < 2^(b+1)) lx hx
  have ry := room_of_low hc (by omega : 2^(b+1)-1 < 2^(b+1)) ly hy
  have rd := low_bound (by omega : 2^b-1 < 2^(b+1)) hd
  have ax (j : ℕ) (hj : j ≤ i) : unpack (2^(b+1)) (a*x) j = a * unpack (2^(b+1)) x j :=
    unpack_mul _ _ _ fun k hk => (rx k (by omega)).trans_lt (by omega)
  rw [← ax i le_rfl, ← unpack_mul c y i (fun j hj => (ry j (by omega)).trans_lt (by omega))]
  have z := unpack_add (R:=2^(b+1)) (x:=a*x) (y:=c*y-a*x) i (by
    intro j hj
    rw [ax j hj]
    have := rx j (by omega)
    have := rd j (by omega)
    omega)
  rw [Nat.add_sub_of_le le] at z
  rw [z]
  exact Nat.le_add_right _ _

#print axioms compareScaled_le
end Uniform2754.CarrierGrid
