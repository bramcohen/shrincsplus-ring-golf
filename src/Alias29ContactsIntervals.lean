import Mathlib.Order.Interval.Finset.Nat
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option maxHeartbeats 300000

def band (base len r : ℕ) :=
  (Ico base (base+len)).filter (fun t => t%2049=r)

def ceiling (len : ℕ) := (len+2048)/2049

theorem bandMax (base len r : ℕ) : (band base len r).card ≤ ceiling len := by
  rewrite [←card_range (ceiling len)]
  refine card_le_card_of_injOn (fun i => (i-base)/2049) ?_ ?_
  · intro i m
    simp only [mem_coe,band,mem_filter,mem_Ico] at m
    simp only [mem_coe,mem_range,ceiling]
    omega
  · intro i u j v e
    simp only [mem_coe,band,mem_filter,mem_Ico] at u v
    dsimp only at e
    omega

theorem bandMin (base len r : ℕ) (hr : r < 2049) :
    len/2049 ≤ (band base len r).card := by
  rewrite [←card_range (len/2049)]
  refine card_le_card_of_injOn (fun i => base + ((r + 2049 - base%2049)%2049) + 2049*i) ?_ ?_
  · intro i m
    simp only [mem_coe,mem_range] at m
    simp only [mem_coe,band,mem_filter,mem_Ico]
    omega
  · intro i _ j _ e;dsimp only at e;omega

def initial (u len target r : ℕ) :=
  band 0 (u*len) r \ band (target*len) len r

theorem initialMax {u len target r : ℕ} (h : target < u) (hr : r < 2049) :
    (initial u len target r).card ≤ ceiling (u*len) - len/2049 := by
  have b : band (target*len) len r ⊆ band 0 (u*len) r := by
    intro i w
    simp only [band,mem_filter,mem_Ico] at w ⊢
    have e := Nat.mul_le_mul_right len (show target+1 ≤ u by omega)
    rw [Nat.add_mul,one_mul] at e
    omega
  rw [initial,card_sdiff_of_subset b]
  have := bandMax 0 (u*len) r;have := bandMin (target*len) len r hr
  omega

theorem ceilingPower {n t : ℕ} (h : t ≤ n) (l : t ≤ 11) :
    ceiling (2^n) * 2^t ≤ 2^n := by
  have e : 2^t ≤ 2049 := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) l) (by decide)
  have f : ceiling (2^n) ≤ 2^(n-t) := by
    have u := Nat.mul_le_mul_left (2^(n-t)) e
    rw [←pow_add,Nat.sub_add_cancel h] at u
    unfold ceiling
    omega
  exact (Nat.mul_le_mul_right _ f).trans_eq (by rw [←pow_add,Nat.sub_add_cancel h])
#print axioms initialMax
#print axioms ceilingPower
end Short2755.Primary.RootGame.Alias29.Reentry
