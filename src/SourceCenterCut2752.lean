import SourceFixedPowers2752

/-! SourceCenterPowers2752.md. -/
namespace Uniform2754.ChainRimPack
open Finset
open _root_.Alias29.Radix (encode extract field)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 65536

def centerBase : ℕ := scale^29

private theorem linear_bound (a : Linear) (ha : a.stay+a.follow ≤ 620000) :
    a.digits ≤ 620000 * scale := by
  have h : 1 ≤ scale := by unfold scale; decide
  rw [Linear.digits]
  calc
    _ ≤ a.stay*scale + a.follow*scale :=
      Nat.add_le_add_right (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a.stay h) _
    _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ ha

theorem center_slice_bound (a : Row) (ha : a.size ≤ 620000) {k l t : ℕ}
    (h : k+l+t ≤ 28) : a.slice k l t ≤ (620000*scale)^28 := by
  unfold Row.size at ha
  have p := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_left (linear_bound a.left (by omega)) k)
    (Nat.pow_le_pow_left (linear_bound a.mid (by omega)) l))
    (Nat.pow_le_pow_left (linear_bound a.right (by omega)) t)
  rw [← pow_add, ← pow_add] at p
  exact p.trans (Nat.pow_le_pow_right (by unfold scale; decide) h)

theorem center_fit : 2025*(620000*scale)^28 < centerBase := by
  unfold centerBase scale
  decide +kernel

private theorem low_part (R n : ℕ) (p : ℕ → ℕ) (fit : ∀ k < n, p k < R) :
    encode R n p < R^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have low := ih (fun k hk => fit k (by omega))
    have top := fit n (Nat.lt_succ_self _)
    rw [encode,sum_range_succ,pow_succ]
    calc
      _ < R^n + p n * R^n := Nat.add_lt_add_right low _
      _ = (p n+1)*R^n := by rw [Nat.add_comm, Nat.add_mul, Nat.one_mul]
      _ ≤ _ := by rw [Nat.mul_comm (R^n) R]; exact Nat.mul_le_mul_right _ top

theorem cut_center (n : ℕ) (p : ℕ → ℕ) (fit : ∀ k < n, p k < centerBase) :
    encode centerBase (n+1) p % centerBase^n = encode centerBase n p := by
  have low := low_part centerBase n p fit
  rw [encode,sum_range_succ, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt low

def centerSeed (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + (a * centerBase) * centerSeed a n

theorem centerSeed_eq (a n : ℕ) :
    centerSeed a n = encode centerBase n (fun k => a^k) := by
  induction n with
  | zero => simp [centerSeed,encode]
  | succ n ih =>
    rw [centerSeed, ih, encode, encode, sum_range_succ']
    simp only [pow_zero,one_mul, pow_succ, Finset.mul_sum]
    rw [Nat.add_comm _ 1]
    exact congrArg (1 + ·) (sum_congr rfl fun _ _ => by ac_rfl)

def seed29 (a : Nat) :=
  if a = 0 then 1 else ((a*centerBase)^29-1)/(a*centerBase-1)

private theorem seed_product (a : Nat) (ha : 1 < a*centerBase) (n : Nat) :
    centerSeed a n * (a*centerBase-1)+1 = (a*centerBase)^n := by
  induction n with
  | zero => simp [centerSeed]
  | succ n ih =>
    rw [centerSeed, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_comm
      (a*centerBase-1), Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt ha),
      Nat.pow_succ, ← ih, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a*centerBase)]

theorem seed29_eq (a : Nat) : seed29 a = centerSeed a 29 := by
  unfold seed29
  split
  next h => subst a; rw [centerSeed, Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
  next h =>
    have hb : 1 < centerBase := by unfold centerBase scale; decide
    have ha := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_left centerBase (Nat.pos_of_ne_zero h))
    rw [← seed_product a ha, Nat.add_sub_cancel, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt ha)]

def centerClip (w r : Nat) := w &&& ((1 <<< (16240*r))-1)

theorem centerClip_eq (w r : Nat) : centerClip w r = w % centerBase^r := by
  rw [centerClip, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
      Nat.pow_mul,centerBase,scale,← Nat.pow_mul 2 560 29]
  <;> rfl

def centerGrow (m b w : ℕ) : ℕ → ℕ
  | 0 => w
  | n+1 => centerClip (centerGrow m b w n) (m-n) * b

theorem centerGrow_eq (m b w : ℕ) (g : ℕ → ℕ → ℕ)
    (start : w = encode centerBase (m+1) (g 0))
    (inc : ∀ n k, g (n+1) k = g n k * b)
    (fit : ∀ n k, k+n ≤ m → g n k < centerBase)
    (n : ℕ) (hn : n ≤ m) :
    centerGrow m b w n = encode centerBase (m-n+1) (g n) := by
  induction n with
  | zero => simpa only [centerGrow,Nat.sub_zero] using start
  | succ n ih =>
    rw [centerGrow, centerClip_eq, ih (by omega), cut_center (m-n) (g n) (fun k hk => fit n k (by omega)),
      show m-(n+1)+1 = m-n by omega, encode, encode, Finset.sum_mul]
    refine sum_congr rfl ?_
    intro k _
    rw [inc]
    ac_rfl

#print axioms centerBase
#print axioms linear_bound
#print axioms center_slice_bound
#print axioms center_fit
#print axioms low_part
#print axioms cut_center
#print axioms centerSeed
#print axioms centerSeed_eq
#print axioms seed29
#print axioms seed_product
#print axioms seed29_eq
#print axioms centerClip
#print axioms centerClip_eq
#print axioms centerGrow
#print axioms centerGrow_eq
end Uniform2754.ChainRimPack
