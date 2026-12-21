import Uniform2754ChainRadiusProofJointShiftArrPoly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Polynomial
noncomputable section
namespace CounterBound
set_option maxHeartbeats 1500000

private abbrev P := Polynomial ℕ

/-- An explicit additive remainder is preserved by polynomial products. -/
private def Below (a b : P) := ∃ c, b = a + c

private theorem same (a : P) : Below a a := ⟨0, (add_zero a).symm⟩

private theorem chain {a b c : P} (h : Below a b) (g : Below b c) : Below a c := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨s+t, add_assoc ..⟩

private theorem times {a b c d : P} (h : Below a b) (g : Below c d) :
    Below (a*c) (b*d) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨a*t+s*(c+t), by rw [add_mul, mul_add a, add_assoc]⟩

private theorem power {a b : P} (h : Below a b) (n : ℕ) : Below (a^n) (b^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact same _
  | succ n ih => rw [pow_succ, pow_succ]; exact times ih h

private def pair (q a b : ℕ) : P := 1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X^(q+1)

private theorem pair_le {a b c d : ℕ} (q : ℕ) (ha : a ≤ c) (hb : b ≤ d) :
    Below (pair q a b) (pair q c d) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨Polynomial.C s * Polynomial.X + Polynomial.C t * Polynomial.X^(q+1), ?_⟩
  simp only [pair, map_add, add_mul]
  ac_rfl

/-- At tag two the first two entries have colors four and two. -/
private def best (f : ℕ → P) : ℕ → P
  | 0 => 1
  | 1 => f 4
  | n+2 => f 1 ^ n * (f 2 * f 4)

private theorem best_eq (f : ℕ → P) (n : ℕ) :
    best f n = palette (if n=0 then 0 else 2) n f := by
  cases n with
  | zero => simp [best,palette]
  | succ n =>
    cases n with
    | zero => simp [best,palette]
    | succ n =>
      simp [best,palette]

private theorem promote (f : ℕ → P) (h : Below (f 1) (f 2)) (g : Below (f 2) (f 4))
    (n t : ℕ) (ht : t ≤ 3) (hn : n=0 → t=0) :
    Below (palette (eraseThree t) n (fun c => f (if t=3 ∧ c=2 then 1 else c)))
      (best f n) := by
  cases n with
  | zero => simp [hn rfl,eraseThree,palette,best]; exact same _
  | succ n =>
    have a := chain h g
    have z : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    cases n with
    | zero =>
      rcases z with rfl|rfl|rfl|rfl <;> simp [eraseThree,palette,best]
      · exact a
      · exact g
      · exact same _
      · exact same _
    | succ n =>
      rcases z with rfl|rfl|rfl|rfl <;>
        simp [eraseThree,palette,best]
      · rw [pow_succ, pow_succ, mul_assoc]
        exact times (same _) (times h a)
      · rw [pow_succ, mul_assoc]
        exact times (same _) (times h g)
      · exact same _
      · exact times (same _) (times h (same _))

private theorem dropY (f : ℕ → P) (n : ℕ) :
    best f n = best f (min n 2) * f 1 ^ (n-2) := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n => simp [best, mul_comm]

private theorem growZ (f : ℕ → P) (h : Below (f 1) (f 2)) (g : Below (f 2) (f 4))
    (n d : ℕ) : Below (best f n * f 1 ^ d) (best f (n+d)) := by
  induction d with
  | zero => simp only [pow_zero, mul_one, Nat.add_zero]; exact same _
  | succ d ih =>
    rw [pow_succ, ←mul_assoc, ←Nat.add_assoc]
    apply chain (times ih (same _))
    generalize n+d = m
    cases m with
    | zero => simp only [best, one_mul]; exact chain h g
    | succ m =>
      cases m with
      | zero =>
        simp only [best, pow_zero, one_mul]
        rw [mul_comm]
        exact times h (same _)
      | succ m =>
        simp only [best,pow_succ]
        rw [mul_right_comm]
        exact same _

private def color (u b q a c : ℕ) :=
  pair q (rateUnit u b false a c) (rateUnit u b true a c)

private def extra (u b q : ℕ) := pair q (num u b) (num u b)

private theorem colors (u b q : ℕ) :
    let Y := color u b q 2
    let Z := color u b q 3
    Below (Y 1) (Y 2) ∧ Below (Y 2) (Y 4) ∧ Below (Z 1) (Z 2) ∧
    Below (Z 2) (Z 4) ∧ Below (Y 1) (Z 1) := by
  dsimp only [color]
  refine ⟨pair_le _ ?_ ?_, pair_le _ ?_ ?_, pair_le _ ?_ ?_, pair_le _ ?_ ?_, pair_le _ ?_ ?_⟩
  all_goals apply Nat.mul_le_mul_right; decide

private theorem spare (u b q : ℕ) (hu : Width u) :
    Below (extra u b q) (color u b q 3 1) := by
  have m : num u b ≤ 2 * (den u b / 4096) := by
    rcases hu with rfl|rfl|rfl <;> unfold num den <;> split_ifs <;> decide
  exact pair_le _ m m

private theorem spare_pow (u b q n x : ℕ) (hu : Width u) :
    Below (extra u b q ^ n) (color u b q 3 1 ^ (n+x)) := by
  have one : Below 1 (color u b q 3 1) := ⟨_, add_assoc ..⟩
  rw [pow_add]
  have h := times (power (spare u b q hu) n) (power one x)
  rwa [one_pow, mul_one] at h

private def band (f : ℕ → P) (n t : ℕ) :=
  palette (eraseThree t) n (fun c => f (if t=3 ∧ c=2 then 1 else c))

private theorem factor (w : Window) (u b q : ℕ) :
    arrivalPoly w u b q =
      band (color u b q 2) w.y w.ty * band (color u b q 3) w.z w.tz *
      extra u b q ^ (q-w.k-w.x-w.y-w.z) := by
  simp [arrivalPoly, blockProduct, erased, band, color, pair, extra, trim]

private theorem chosen (f : ℕ → P) (n : ℕ) :
    band f n (if n=0 then 0 else 2) = best f n := by
  rw [best_eq]
  unfold band
  split <;> simp [eraseThree]

/-- The candidate for a fixed retained yellow count. Only counts zero to two are used. -/
def counterWindow (k q a : ℕ) : Window :=
  let r := q-k-a
  ⟨k,0,a,r,0,if a=0 then 0 else 2,if r=0 then 0 else 2⟩

/-- Promote both tags, keep at most two yellow entries, then fill all unused slots
    with blue entries. Every surplus yellow or spare factor is covered by a blue one. -/
theorem arrival_le (w : Window) (u b q : ℕ) (hu : Width u)
    (hw : w.k+w.x+w.y+w.z ≤ q) (hy : w.ty ≤ 3) (hz : w.tz ≤ 3)
    (ey : w.y=0 → w.ty=0) (ez : w.z=0 → w.tz=0) (r : ℕ) :
    (arrivalPoly w u b q).coeff r ≤
      (arrivalPoly (counterWindow w.k q (min w.y 2)) u b q).coeff r := by
  let Y := color u b q 2
  let Z := color u b q 3
  obtain ⟨a,c,d,e,g⟩ := colors u b q
  let m := min w.y 2
  let n := q-w.k-w.x-w.y-w.z
  have h : Below (arrivalPoly w u b q)
      (arrivalPoly (counterWindow w.k q m) u b q) := by
    rw [factor, factor]
    simp only [counterWindow, chosen, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
    apply chain (times (times (promote Y a c _ _ hy ey) (promote Z d e _ _ hz ez))
      (spare_pow u b q n w.x hu))
    rw [dropY Y w.y]
    have order : q-w.k-m = w.z+((w.y-2)+(n+w.x)) := by unfold n m; omega
    rw [order]
    have z := chain (times (same (best Z w.z))
      (times (power g (w.y-2)) (same (Z 1 ^ (n+w.x)))))
      (by rw [←pow_add]; exact growZ Z d e w.z _)
    convert times (same (best Y m)) z using 1
    unfold m Y Z n
    ac_rfl
  obtain ⟨rest, eq⟩ := h
  change _ ≤ (arrivalPoly (counterWindow w.k q m) u b q).coeff r
  rw [eq,coeff_add]
  exact Nat.le_add_right ..

#print axioms arrival_le
end CounterBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
