import Uniform2754ChainThreeCubic
import Mathlib.Data.Nat.Choose.Sum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.Cubic
open Finset
set_option maxHeartbeats 2500000

set_option exponentiation.threshold 32000
namespace Pack
variable {ι : Type}

def digit (R i x : ℕ) := x / R^i % R

def field (S : Finset ι) (m y : ι → ℕ) (i : ℕ) :=
  ∑ x ∈ S, m x * (y x).choose i

private theorem small (R : ℕ) (f : ℕ → ℕ) (d : ℕ) (fits : ∀ i < d, f i < R) :
    (∑ i ∈ range d, R^i * f i) < R^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    have h := ih fun i hi => fits i (by omega)
    have b := Nat.mul_le_mul_left (R^d) (show f d + 1 ≤ R from fits d (by omega))
    rw [Nat.mul_add, Nat.mul_one] at b
    omega

private theorem expand (R d n : ℕ) :
    (R+1)^n = (∑ i ∈ range d, R^i * n.choose i) +
      R^d * ∑ j ∈ range (n+1), R^j * n.choose (d+j) := by
  rw [add_pow]
  simp only [one_pow,mul_one,Nat.cast_id]
  have pad : (∑ i ∈ range (n+1), R^i * n.choose i) =
      ∑ i ∈ range (d+(n+1)), R^i * n.choose i := by
    refine sum_subset (range_mono (by omega)) ?_
    intro i _ no
    rw [mem_range] at no
    rw [Nat.choose_eq_zero_of_lt (by omega : n<i), mul_zero]
  rw [pad, sum_range_add, mul_sum]
  simp only [pow_add, mul_assoc]

/-- Reading the i-th digit in base R of a word constructed at R+1
contracts all source weights against the i-th binomial coefficient. -/
theorem read (S : Finset ι) (m y : ι → ℕ) (R i : ℕ)
    (fits : ∀ j ≤ i, field S m y j < R) :
    digit R i (∑ x ∈ S, m x * (R+1)^y x) = field S m y i := by
  have pos : 0 < R := Nat.zero_lt_of_lt (fits i le_rfl)
  let tail := fun x => ∑ j ∈ range (y x+1), R^j * (y x).choose (i+1+j)
  have eq : (∑ x ∈ S, m x * (R+1)^y x) =
      (∑ j ∈ range (i+1), R^j * field S m y j) +
        R^(i+1) * ∑ x ∈ S, m x * tail x := by
    simp_rw [expand R (i+1), mul_add]
    rw [sum_add_distrib]
    congr 1
    · simp only [field, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
    · rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have low := small R (field S m y) i fun j h => fits j h.le
  rw [digit, eq, sum_range_succ, pow_succ, add_assoc, mul_assoc (R^i), ←mul_add,
    Nat.add_mul_div_left _ _ (Nat.pow_pos pos), Nat.div_eq_of_lt low, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fits i le_rfl)]

def word (S : Finset ι) (r : ι → Row) (R P : ℕ) :=
  ∑ i ∈ S, ((r i).mass * R^((r i).b+(r i).c)) * P^(r i).b

def mass (r : ι → Row) (R : ℕ) (i : ι) := (r i).mass * R^((r i).b+(r i).c)

def tag (r : ι → Row) (i : ι) := (r i).mass * (r i).b

def count (r : ι → Row) (i : ι) := (r i).b + (r i).c

structure Fits (S : Finset ι) (r : ι → Row) (R P : ℕ) : Prop where
  plane : ∀ j ≤ 1, field S (mass r (R+1)) (fun i => (r i).b) j < P
  plain : ∀ j ≤ 3, field S (fun i => (r i).mass) (count r) j < R
  tagged : ∀ j ≤ 2, field S (tag r) (fun i => count r i - 1) j < R

def decode (R P z : ℕ) : Moments where
  plain n := n.val.factorial * digit R n.val (digit P 0 z)
  tagged n := n.val.factorial * digit R n.val (digit P 1 z / (R+1))

theorem decode_eq (S : Finset ι) (r : ι → Row) (R P : ℕ) (ok : Fits S r R P) :
    decode R P (word S r (R+1) (P+1)) = collect S r := by
  have p0 := read S (mass r (R+1)) (fun i => (r i).b) P 0
    (fun j h => ok.plane j (by omega))
  have p1 := read S (mass r (R+1)) (fun i => (r i).b) P 1 ok.plane
  change digit P 0 (word S r (R+1) (P+1)) = _ at p0
  change digit P 1 (word S r (R+1) (P+1)) = _ at p1
  have shifted : field S (mass r (R+1)) (fun i => (r i).b) 1 / (R+1) =
      ∑ i ∈ S, tag r i * (R+1)^(count r i-1) := by
    have e : field S (mass r (R+1)) (fun i => (r i).b) 1 =
        (R+1) * ∑ i ∈ S, tag r i * (R+1)^(count r i-1) := by
      rw [field,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [mass,tag,count,Nat.choose_one_right]
      cases (r i).b with
      | zero => simp
      | succ b =>
        rw [Nat.succ_add,Nat.succ_sub_one,pow_succ]
        ring
    rw [e,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  unfold decode collect
  congr 1
  · funext n
    rw [p0]
    simp only [field, Nat.choose_zero_right, mul_one, mass]
    rw [read S (fun i => (r i).mass) (fun i => (r i).b + (r i).c) R n.val
      (fun j h => ok.plain j (by omega)),field,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact mul_left_comm _ _ _
  · funext n
    rw [p1,shifted,read S (tag r) (fun i => count r i-1) R n.val
      (fun j h => ok.tagged j (by omega)),field,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    unfold tag count
    ring

private theorem chooseBound {n j : ℕ} (hn : n ≤ 29) (hj : j ≤ 3) :
    n.choose j ≤ 29^j := by
  have a : n.choose j ≤ n.descFactorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  refine a.trans ?_
  clear a
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem fieldBound (S : Finset ι) (m y : ι → ℕ) (M j : ℕ)
    (hm : ∀ i ∈ S, m i ≤ M) (hy : ∀ i ∈ S, y i ≤ 29) (hj : j ≤ 3) :
    field S m y j ≤ S.card * (M * 29^j) := by
  refine (sum_le_sum (s:=S) (g:=fun _ => M * 29^j) (fun i hi =>
    Nat.mul_le_mul (hm i hi) (chooseBound (hy i hi) hj))).trans ?_
  simp

theorem fitsAt (S : Finset ι) (r : ι → Row)
    (M R P : ℕ) (hp : 1 ≤ R)
    (height : 465 * (M * R^29 * 29^1) < P-1)
    (width : 465 * (M * 29^3) < R-1)
    (tagWidth : 465 * (M * 29 * 29^2) < R-1)
    (len : S.card ≤ 465) (size : ∀ i ∈ S, count r i ≤ 29)
    (lo : ∀ i ∈ S, (r i).mass ≤ M) :
    Fits S r (R-1) (P-1) := by
  constructor
  · intro j hj
    have m : ∀ i ∈ S, mass r (R-1+1) i ≤ M * (R)^29 := by
      intro i hi
      apply Nat.mul_le_mul (lo i hi)
      rw [Nat.sub_add_cancel hp]
      exact Nat.pow_le_pow_right hp (size i hi)
    have b : ∀ i ∈ S, (r i).b ≤ 29 := fun i hi => (Nat.le_add_right _ _).trans (size i hi)
    exact (fieldBound S _ _ _ _ m b (by omega : j ≤ 3)).trans_lt
      ((Nat.mul_le_mul len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))).trans_lt
        height)
  · intro j hj
    exact (fieldBound S _ _ _ _ lo size hj).trans_lt
      ((Nat.mul_le_mul len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))).trans_lt
        width)
  · intro j hj
    have m : ∀ i ∈ S, tag r i ≤ M * 29 := fun i hi =>
      Nat.mul_le_mul (lo i hi) ((Nat.le_add_right _ _).trans (size i hi))
    have b : ∀ i ∈ S, count r i - 1 ≤ 29 := fun i hi => (Nat.sub_le _ _).trans (size i hi)
    exact (fieldBound S _ _ _ _ m b (by omega : j ≤ 3)).trans_lt
      ((Nat.mul_le_mul len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))).trans_lt
        tagWidth)

/-- A slice has at most 465 possible pairs with B+C ≤ 29.
Allow 192 bits per nonnegative source value and 32 bits of headroom. -/
theorem fits28 (S : Finset ι) (r : ι → Row)
    (len : S.card ≤ 465) (size : ∀ i ∈ S, count r i ≤ 29)
    (lo : ∀ i ∈ S, (r i).mass ≤ 2^192) :
    Fits S r (2^224-1) (2^6720-1) :=
  fitsAt S r (2^192) (2^224) (2^6720) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) len size lo

theorem packedContract (S : Finset ι) (r : ι → Row) (w : Weights)
    (len : S.card ≤ 465) (size : ∀ i ∈ S, count r i ≤ 29)
    (lo : ∀ i ∈ S, (r i).mass ≤ 2^192) :
    (∑ i ∈ S, raw w (r i)) =
      evaluate w (decode (2^224-1) (2^6720-1) (word S r (2^224) (2^6720))) := by
  have h := decode_eq S r _ _ (fits28 S r len size lo)
  rw [Nat.sub_add_cancel (by decide : 1 ≤ 2^224),
    Nat.sub_add_cancel (by decide +kernel : 1 ≤ 2^6720)] at h
  rw [h,contract]

/-- A digit of a bounded sequence, starting from its least significant entry. -/
theorem laneDigit (R : ℕ) (pos : 0 < R) (n s : ℕ) (f : ℕ → ℕ)
    (hs : s < n) (small : ∀ i < n, f i < R) :
    digit R s (∑ i ∈ range n, R^i * f i) = f s := by
  induction s generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, pow_zero,Nat.div_one,sum_range_succ',add_comm]
      simp only [pow_zero,one_mul,pow_succ',mul_assoc,←mul_sum]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small 0 hs)]
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,pow_succ',←Nat.div_div_eq_div_mul,sum_range_succ',add_comm]
      simp only [pow_zero,one_mul,pow_succ',mul_assoc,←mul_sum]
      rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (small 0 (by omega)),zero_add]
      exact ih n (fun i => f (i+1)) (by omega) (fun i h => small (i+1) (by omega))

def withMass (r : ι → Row) (m : ι → ℕ) (i : ι) : Row := {r i with mass := m i}

def lanes (m : ℕ → ι → ℕ) (i : ι) :=
  ∑ l ∈ range 4, (2^224)^l * m l i

def project (l : ℕ) (v : Moments) : Moments where
  plain n := digit (2^224) l (v.plain n)
  tagged n := digit (2^224) l (v.tagged n)

private theorem laneSum (S : Finset ι) (m : ℕ → ι → ℕ) (a : ι → ℕ)
    (len : S.card ≤ 465) (bounds : ∀ l < 4, ∀ i ∈ S, m l i ≤ 2^192)
    (small : ∀ i ∈ S, a i ≤ 29^3) (l : ℕ) (hl : l < 4) :
    digit (2^224) l (∑ i ∈ S, lanes m i * a i) = ∑ i ∈ S, m l i * a i := by
  simp only [lanes,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum]
  apply laneDigit (2^224) (by decide) 4 l (fun s => ∑ i ∈ S, m s i * a i) hl
  intro s hs
  have h := sum_le_sum (s:=S) (g:=fun _ => (2:ℕ)^192 * 29^3)
    (fun i hi => Nat.mul_le_mul (bounds s hs i hi) (small i hi))
  rw [sum_const, smul_eq_mul] at h
  exact h.trans_lt ((Nat.mul_le_mul_right _ len).trans_lt (by decide +kernel))

private theorem fallBound (n j : ℕ) (hn : n ≤ 29) : n.descFactorial j ≤ 29^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ,pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem four (S : Finset ι) (r : ι → Row) (w : Weights) (m : ℕ → ι → ℕ)
    (len : S.card ≤ 465) (size : ∀ i ∈ S, count r i ≤ 29)
    (bounds : ∀ l < 4, ∀ i ∈ S, m l i ≤ 2^192) (l : ℕ) (hl : l < 4) :
    (∑ i ∈ S, raw w (withMass r (m l) i)) =
      evaluate w (project l (decode (2^896-1) (2^26880-1)
        (word S (withMass r (lanes m)) (2^896) (2^26880)))) := by
  let M : ℕ := ∑ i ∈ range 4, (2^224)^i * 2^192
  have bound : ∀ i ∈ S, (withMass r (lanes m) i).mass ≤ M := by
    intro i hi
    exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (bounds s (mem_range.mp hs) i hi)
  have ok := fitsAt S (withMass r (lanes m)) M (2^896) (2^26880)
    (by decide +kernel) (by unfold M; decide +kernel) (by unfold M; decide +kernel)
    (by unfold M; decide +kernel) len size bound
  have h := decode_eq S _ _ _ ok
  rw [Nat.sub_add_cancel (by decide +kernel : 1 ≤ 2^896),
    Nat.sub_add_cancel (by decide +kernel : 1 ≤ 2^26880)] at h
  rw [h,contract]
  apply congrArg (evaluate w)
  unfold project collect
  congr 1
  · funext n
    symm
    apply laneSum S m (fun i => (count r i).descFactorial n.val) len bounds _ l hl
    intro i hi
    exact (fallBound _ _ (size i hi)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · funext n
    symm
    apply laneSum S m (fun i => (r i).b * (count r i-1).descFactorial n.val) len bounds _ l hl
    intro i hi
    have b : (r i).b ≤ 29 := (Nat.le_add_right _ _).trans (size i hi)
    exact (Nat.mul_le_mul b ((fallBound _ _ ((Nat.sub_le _ _).trans (size i hi))).trans
      (Nat.pow_le_pow_right (by decide) (by omega : n.val ≤ 2)))).trans (by decide)

#print axioms four
end Pack
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.Cubic
