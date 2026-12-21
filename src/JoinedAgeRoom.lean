import JoinedAgeGate
import JoinedAgeCost

namespace JoinedAge.Gate

private theorem band_le (tag count : Nat) (f : Nat → Nat) (empty : count = 0 → tag = 0)
    (h : ∀ c, c ≤ 4 → f c ≤ 2^15) : band tag count f ≤ (2^15)^count := by
  let t := if tag = 3 then 2 else tag
  let u := min t count
  let a := if t = 2 then 1 else 0
  have eq : count-u+(u-a+a) = count := by
    unfold a u t
    repeat' first | omega | split
  refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (h 1 (by decide)) (count-u))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (h 2 (by decide)) (u-a))
      (Nat.pow_le_pow_left (h 4 (by decide)) a))) ?_
  rw [← Nat.pow_add, ← Nat.pow_add, eq]
  exact Nat.le_refl _

private theorem rate_le (a s c : Nat) (hc : c ≤ 4) : rate a s c ≤ 8 := by
  unfold rate
  repeat' first | omega | split

theorem base_le (D num q k x y z b t : Nat) (hd : D / 4096 ≤ 2016) (hn : num ≤ 2017)
    (valid : k+x+y+z ≤ q) (yb : y = 0 → b = 0) (zt : z = 0 → t = 0) :
    base D num q k x y z b t ≤ 1 + (2^15)^q := by
  let adj := fun a c : Nat => if (a=2 ∧ b=3 ∨ a=3 ∧ t=3) ∧ c=2 then 1 else c
  let part := fun a c => 1 + rate a 0 (adj a c) * (D/4096) * 1 +
    rate a 2 (adj a c) * (D/4096) * 1
  have le (a c : Nat) (hc : c ≤ 4) : part a c ≤ 2^15 := by
    have h : adj a c ≤ 4 := by unfold adj; split <;> omega
    have h0 := Nat.mul_le_mul (rate_le a 0 _ h) hd
    have h2 := Nat.mul_le_mul (rate_le a 2 _ h) hd
    unfold part
    omega
  have extra : 1 + num*1 + num*1 ≤ 2^15 := by omega
  apply Nat.add_le_add_left
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (band_le b y _ yb (le 2))
    (band_le t z _ zt (le 3))) (Nat.pow_le_pow_left extra (q-k-x-y-z))) ?_
  rw [← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem sum_le {f : Nat → Nat} {v : Nat} (le : ∀ j, f j ≤ v) (n : Nat) :
    sumN f n ≤ n*v := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, Nat.succ_mul]
    exact Nat.add_le_add ih (le n)

theorem arrival_le (D num q k x y z b t n : Nat) (hd : D / 4096 ≤ 2016) (hn : num ≤ 2017)
    (valid : k+x+y+z ≤ q) (yb : y = 0 → b = 0) (zt : z = 0 → t = 0) :
    sumN (arrival q n (word D num q k x y z b t)) (n+1) ≤ (n+1)*(2^15)^q := by
  apply sum_le
  intro j
  unfold arrival
  have h := Nat.lt_of_lt_of_le (word_lt D num q k x y z b t (j + (q+1)*(n-j)))
    (base_le D num q k x y z b t hd hn valid yb zt)
  omega

#print axioms arrival_le
end JoinedAge.Gate
