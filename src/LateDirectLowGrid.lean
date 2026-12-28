import Uniform2754ChainPrefixProofUnify

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.LowGrid
open Contacts Paths Finset _root_.Alias29.Radix
noncomputable section
set_option maxHeartbeats 2400000

def place {H : Type} [Fintype H] [DecidableEq H] (m : ℕ) (p : Pick H) :=
  (m+1)*load p false + m*load p true

variable {n m R d e : ℕ}

theorem expand (L : List (Bool → ℕ)) (m R : ℕ) :
    pack R (ticks L.get) (place m) = Packed.value L (R^(m+1)) (R^m) := by
  rw [← Packed.point]
  unfold pack place ticks
  simp_rw [pow_add R ((m+1)*_) (m*_), pow_mul R (m+1), pow_mul R m,
    ← powers (R^(m+1)) (R^m), ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j v => multipliers L.get j v * token (R^(m+1)) (R^m) v)]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [token,multipliers]
  ring

theorem coord {x y : ℕ} (ed : e ≤ d) (dm : d < m) :
    (m+1)*x + m*y = m*d+e ↔ x = e ∧ y = d-e := by
  rw [show (m+1)*x + m*y = m*(x+y)+x by ring]
  constructor
  · intro h
    have hi : x+y ≤ d := by
      by_contra bad
      have v := Nat.mul_le_mul_left m (show d+1 ≤ x+y by omega)
      rw [Nat.mul_add, mul_one] at v
      omega
    have lo : d ≤ x+y := by
      by_contra bad
      have v := Nat.mul_le_mul_left m (show x+y+1 ≤ d by omega)
      rw [Nat.mul_add, mul_one] at v
      omega
    rw [le_antisymm hi lo] at h
    omega
  rintro ⟨rfl,rfl⟩
  rw [Nat.add_sub_of_le ed]

theorem read (L : List (Bool → ℕ)) (len : L.length ≤ n) (ed : e ≤ d) (dn : d ≤ n)
    (dm : d < m) (cap : Packed.value L 1 1 < R) :
    unpack R (Packed.value L (R^(m+1)) (R^m)) (m*d+e) =
      unpack (Packed.base L) (Packed.packed L n) (e+(n+1)*(d-e)) := by
  have small : (∑ p, ticks L.get p) < R := by
    have t := expand L m 1
    simp only [pack,one_pow,mul_one] at t
    rwa [t]
  have size : Fintype.card (Fin L.length) ≤ n := by simpa
  have hi : ∀ p : Pick (Fin L.length), place m p < (m+1)*n + m*n + 1 := by
    intro p
    exact Nat.lt_succ_of_le (Nat.add_le_add
      (Nat.mul_le_mul_left _ ((loadMax p false).trans size))
      (Nat.mul_le_mul_left _ ((loadMax p true).trans size)))
  have pos : m*d+e < (m+1)*n + m*n + 1 := by
    have := Nat.mul_le_mul_left m dn
    rw [Nat.add_mul,one_mul]
    omega
  have rect : e+(n+1)*(d-e) < (n+1)^2 := by
    have := Nat.mul_le_mul_left (n+1) (show d-e ≤ n by omega)
    nlinarith
  have base : (∏ j, (1+L.get j false+L.get j true)) < Packed.base L := by
    simpa [Packed.base,← Packed.point] using Nat.lt_succ_self (Packed.value L 1 1)
  have same : Packed.packed L n = Paired.code L.get n (Packed.base L) :=
    (Packed.point L _ _).symm
  rw [← expand, recover _ _ _ _ hi small _ pos, same, getCode L.get n _ size base _ rect]
  unfold atDegree
  congr 1
  ext p
  have hx := (loadMax p false).trans size
  rw [mem_filter,mem_filter]
  simp only [mem_univ,true_and,place,coord ed dm,address]
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
  intro hxy
  have left := congrArg (fun t => t % (n+1)) hxy
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx),
    Nat.mod_eq_of_lt (show e < n+1 by omega)] at left
  rw [left] at hxy
  exact ⟨left,Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+1) (Nat.add_left_cancel hxy)⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.LowGrid
