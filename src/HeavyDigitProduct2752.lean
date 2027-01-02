import HeavyDigitMix2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

namespace Mix

def small (m : Mix) := m.a + m.b + m.c ≤ 4096
def factor (B w : ℕ) (m : Mix) := m.combine 1 B (B^w)
def product (B w : ℕ) (xs : List Mix) := (xs.map (factor B w)).prod

theorem combine_bound {m : Mix} (h : m.small) {u x y z : ℕ}
    (hx : x ≤ u) (hy : y ≤ u) (hz : z ≤ u) : m.combine x y z ≤ u*4096 := by
  calc
    _ ≤ m.a*u + m.b*u + m.c*u := Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
      (Nat.mul_le_mul_left _ hz)
    _ ≤ _ := by rw [← add_mul,← add_mul,mul_comm]; exact Nat.mul_le_mul_left _ h

theorem multiply {B w u x : ℕ} {m : Mix} (pos : 0 < B) (h : m.small)
    (old : Bounded B x u) (fit : u*4096 < B) :
    Bounded B (factor B w m * x) (u*4096) ∧
      ∀ i, w ≤ i → 1 ≤ i → digit B (factor B w m * x) i =
        m.combine (digit B x i) (digit B x (i-1)) (digit B x (i-w)) := by
  have e : factor B w m * x = m.combine x (B^1*x) (B^w*x) := by
    unfold factor combine
    ring
  have le (i : ℕ) := combine_bound h (old i)
    (bounded_shift pos old 1 i) (bounded_shift pos old w i)
  have eq := combine_digit m pos x (B^1*x) (B^w*x) (fun i => (le i).trans_lt fit)
  rw [e]
  constructor
  · intro i
    rw [eq]
    exact le i
  · intro i hw hi
    rw [eq,digit_shift pos,digit_shift pos,if_pos hw,if_pos hi]

theorem bounded_product {B u x : ℕ} (w : ℕ) (pos : 0 < B) (old : Bounded B x u)
    (xs : List Mix) (ok : ∀ m ∈ xs, m.small) (fit : u*4096^xs.length < B) :
    Bounded B (product B w xs * x) (u*4096^xs.length) := by
  induction xs with
  | nil => simpa [product] using old
  | cons m xs ih =>
    rw [List.length_cons,pow_succ,← mul_assoc] at fit
    have tail : u*4096^xs.length < B := by omega
    rw [product,List.map_cons,List.prod_cons,mul_assoc,List.length_cons,pow_succ,← mul_assoc u (4096^xs.length) 4096]
    exact (multiply (w:=w) pos (ok m (by simp))
      (ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) tail) fit).1

end Mix

#print axioms Mix.combine_bound
#print axioms Mix.multiply
#print axioms Mix.bounded_product
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
