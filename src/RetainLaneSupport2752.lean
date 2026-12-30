import RetainLanes2752

namespace RetainPacked2752.LaneSupport
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev B : Nat := 2^128

inductive Rep (n : Nat) : Nat → Nat → Prop
  | single (a i j : Nat) (h : i+j ≤ n) : Rep n a (a * B^(29*j+i))
  | join {a b v w : Nat} : Rep n a v → Rep n b w → Rep n (a+b) (v+w)

theorem times {n m a b v w : Nat} (h : Rep n a v) (g : Rep m b w) :
    Rep (n+m) (a*b) (v*w) := by
  induction h with
  | join _ _ ha hb => rw [Nat.add_mul, Nat.add_mul]; exact .join ha hb
  | single a i j hij =>
    induction g with
    | join _ _ ha hb => rw [Nat.mul_add, Nat.mul_add]; exact .join ha hb
    | single b x y hxy =>
      have eq : 29*(j+y)+(i+x) = 29*j+i+(29*y+x) := by omega
      have H := Rep.single (n := n+m) (a*b) (i+x) (j+y) (by omega)
      rw [eq, Nat.pow_add] at H
      rw [Nat.mul_mul_mul_comm a _ b]
      exact H

def Fits (n v : Nat) := ∃ a, a ≤ 17^n ∧ Rep n a v

theorem unit : Fits 0 1 := by
  exact ⟨1,Nat.le_refl _,Rep.single 1 0 0 (Nat.le_refl _)⟩

theorem product {n m v w : Nat} (h : Fits n v) (g : Fits m w) : Fits (n+m) (v*w) := by
  obtain ⟨a,ha,ra⟩ := h
  obtain ⟨b,hb,rb⟩ := g
  exact ⟨a*b, Nat.pow_add 17 n m ▸ Nat.mul_le_mul ha hb, times ra rb⟩

theorem base (x y : Nat) (h : x+y ≤ 16) :
    Fits 1 (x*B^1 + (y*B^29 + 1)) := by
  refine ⟨x+(y+1), by omega, ?_⟩
  exact .join (.single x 1 0 (by decide))
    (.join (.single y 0 1 (by decide)) (.single 1 0 0 (by decide)))

theorem fits_factor (x y n : Nat) (h : x+y ≤ 16) : Fits n (factor x y n) := by
  unfold factor
  induction n with
  | zero => exact unit
  | succ n ih => rw [Nat.pow_succ]; exact product ih (base x y h)

theorem gap {n a v x y : Nat} (h : Rep n a v) (lo : n < x+y) (hi : x+y ≤ 28) :
    ∃ r s, v = r + B^(29*y+x+1)*s ∧ r ≤ a*B^(29*y+x-1) := by
  induction h with
  | single a i j hij =>
    by_cases lt : 29*j+i < 29*y+x
    · exact ⟨_,0, by rw [Nat.mul_zero, Nat.add_zero],
        Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0 < B) (by omega))⟩
    · have he : 29*j+i = 29*y+x+1+(29*j+i-(29*y+x+1)) := by omega
      refine ⟨0,a*B^(29*j+i-(29*y+x+1)),?_,Nat.zero_le _⟩
      conv => lhs; rw [he, Nat.pow_add]
      rw [Nat.zero_add, Nat.mul_left_comm]
  | join _ _ ha hb =>
    obtain ⟨r,s,hv,hr⟩ := ha
    obtain ⟨t,u,hw,ht⟩ := hb
    refine ⟨r+t,s+u,?_,?_⟩
    · rw [hv, hw, Nat.mul_add, Nat.add_add_add_comm]
    · rw [Nat.add_mul]; exact Nat.add_le_add hr ht

theorem absent {n v x y : Nat} (h : Fits n v) (lo : n < x+y) (hi : x+y ≤ 28) :
    coeff v x y = 0 := by
  obtain ⟨a,ha,rep⟩ := h
  obtain ⟨r,s,hv,hr⟩ := gap rep lo hi
  have ha' : a < B := Nat.lt_of_le_of_lt (Nat.le_trans ha
    (Nat.pow_le_pow_right (by decide : 0 < 17) (by omega : n ≤ 28))) (by decide)
  have lt : r < B^(29*y+x) := by
    have hs := Nat.lt_of_le_of_lt hr
      (Nat.mul_lt_mul_of_pos_right ha' (Nat.pow_pos (by decide : 0 < B)))
    rw [Nat.mul_comm B, ← Nat.pow_succ, show (29*y+x-1).succ = 29*y+x by omega] at hs
    exact hs
  change v / B^(29*y+x) % B = 0
  rw [hv, Nat.pow_succ, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < B)),
    Nat.div_eq_of_lt lt, Nat.zero_add, Nat.mul_mod_right]

end RetainPacked2752.LaneSupport
