import Uniform2754ChainWarmProofTraceLight
namespace WarmCore.Intake.Light.Bulk
open Token
set_option exponentiation.threshold 65536
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def width := 2^256
def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (pack f n) (Nat.shiftLeft (f n) (256*n))

theorem pack_step (f : Nat → Nat) (n : Nat) : pack f (n+1) = pack f n + (f n <<< (256*n)) := rfl

theorem pack_lt (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i < width) :
    pack f n < 2^(256*n) := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    rw [pack_step,Nat.shiftLeft_eq,Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^256)]
    have e := Nat.add_lt_add_right (ih fun i hi => h i (by omega)) (f n * 2^(256*n))
    apply Nat.lt_of_lt_of_le e
    rw [Nat.add_comm,←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (h n (by omega))

theorem pack_get (f : Nat → Nat) (n i : Nat) (h : ∀ j, j < n → f j < width)
    (hi : i < n) : Bits.part 256 (pack f n) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ j, j < n → f j < width := fun j hj => h j (by omega)
    rw [pack_step,Nat.shiftLeft_eq,Bits.part,Nat.shiftRight_eq_div_pow]
    by_cases e : i = n
    · subst i
      rw [Nat.add_mul_div_right _ _ (by exact Nat.two_pow_pos _),Nat.div_eq_of_lt (pack_lt f n h'),
        Nat.zero_add]
      exact Nat.mod_eq_of_lt (h n (by omega))
    have hi' : i < n := by omega
    have k : 256*n = 256 + 256*(n-i-1) + 256*i := by omega
    rw [k,Nat.pow_add,←Nat.mul_assoc,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.pow_add,Nat.mul_comm (2^256),←Nat.mul_assoc,Nat.add_mul_mod_self_right]
    simpa only [Bits.part,Nat.shiftRight_eq_div_pow] using ih h' hi'

/-- One lane per (k,m,G) with k+m ≤ 9 and G ≤ 1.
The diagonal r = k+m+g stays fixed through a transition. -/
def address (s k G : Nat) := s*(s+1)+2*k+G

def level (j : Nat) :=
  if j < 2 then 0 else if j < 6 then 1 else if j < 12 then 2 else
  if j < 20 then 3 else if j < 30 then 4 else if j < 42 then 5 else
  if j < 56 then 6 else if j < 72 then 7 else if j < 90 then 8 else 9

def decode (j : Nat) :=
  let s := level j
  let t := j-s*(s+1)
  (s,t/2,t%2)

theorem address_ok (s k G : Nat) (hs : s ≤ 9) (hk : k ≤ s) (hg : G ≤ 1) :
    address s k G < 110 ∧ decode (address s k G) = (s,k,G) := by
  have tab : (List.range 10).all (fun a => (List.range (a+1)).all fun b =>
      (List.range 2).all fun e =>
        decide (address a b e < 110 ∧ decode (address a b e) = (a,b,e))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tab s (List.mem_range.mpr (by omega))) k
      (List.mem_range.mpr (by omega))) G (List.mem_range.mpr (by omega)))

def count (r : Nat) := (min r 9 + 1) * (min r 9 + 2)

theorem addr_lt (s k G r : Nat) (hs : s ≤ 9) (hk : k ≤ s) (hg : G ≤ 1) (hr : s ≤ r) :
    address s k G < count r := by
  have h : s ≤ min r 9 := by omega
  have e := Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ (Nat.succ_le_succ h))
  apply Nat.lt_of_lt_of_le _ e
  unfold address
  rw [Nat.succ_mul s,Nat.mul_succ s (s+1)]
  omega

def lane (V : Samples) (r i F j : Nat) :=
  Flow.atNat j fun j =>
  let z := decode j
  if r < z.1 then 0 else V z.2.1 i (r-z.1) F z.2.2 (z.1-z.2.1)

/-- The greatest possible valid word is one below the sentinel.
All later additions are nonnegative, so an overflow cannot disappear. -/
def sentinel := 2^28160

def SparseAt (stage : Nat) (V : Samples) :=
  ∀ k i g F G m, (stage = 0 ∧ 0 < g) ∨ (0 < stage ∧ 9 < k+i) ∨ (1 < stage ∧ 9 < g) → V k i g F G m = 0

/-- Number of potentially nonzero pairs in the band k+m=s. -/
def span (stage i g s : Nat) :=
  if (stage = 0 ∧ 0 < g) ∨ (1 < stage ∧ 9 < g) then 0 else
  if stage = 0 then s+1 else if 9 < i then 0 else min s (9-i)+1

def band (V : Samples) (i F g s start : Nat) : Nat → Nat
  | 0 => start
  | k+1 =>
    let a := V k i g F 0 (s-k)
    let b := V k i g F 1 (s-k)
    if Nat.blt (Nat.lor a b) width then
      Nat.add (band V i F g s start k)
        (Nat.shiftLeft (Nat.add a (Nat.shiftLeft b 256)) (256*address s k 0))
    else sentinel

/-- Append bands in address order, omitting their known zero suffixes. -/
def diag (stage : Nat) (V : Samples) (r i F : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => band V i F (r-s) s (diag stage V r i F s) (span stage i (r-s) s)

def Sound (f : Nat → Nat) (n x : Nat) := x = pack f n ∧ ∀ j, j < n → f j < width

theorem Sound.step {f : Nat → Nat} {n x : Nat} (e : Sound f n x) (h : f n < width) :
    Sound f (n+1) (x + (f n <<< (256*n))) := by
  refine ⟨by rw [pack_step,e.1],?_⟩
  intro j hj
  by_cases he : j = n
  · exact he.symm ▸ h
  exact e.2 j (by omega)

theorem Sound.pair {f : Nat → Nat} {n x a b : Nat} (e : Sound f n x)
    (ha : f n = a) (hb : f (n+1) = b) (h : a < width ∧ b < width) :
    Sound f (n+2) (x + ((a + (b <<< 256)) <<< (256*n))) := by
  subst a b
  have t := (e.step h.1).step h.2
  rw [Nat.add_assoc x, Nat.mul_succ, Nat.add_comm (256*n), Nat.shiftLeft_add] at t
  simpa only [Nat.shiftLeft_eq,Nat.add_mul] using t

theorem lane_eq (V : Samples) (r i F s k G : Nat) (hs : s ≤ 9) (hr : s ≤ r)
    (hk : k ≤ s) (hG : G ≤ 1) :
    lane V r i F (address s k G) = V k i (r-s) F G (s-k) := by
  simp only [lane,Flow.atNat_eq,(address_ok s k G hs hk hG).2,if_neg (show ¬r<s by omega)]

theorem band_ok (stage : Nat) (V : Samples) (r i F s start : Nat)
    (hs : s ≤ 9) (hr : s ≤ r) (hv : SparseAt stage V)
    (base : start < sentinel → Sound (lane V r i F) (s*(s+1)) start)
    (ok : band V i F (r-s) s start (span stage i (r-s) s) < sentinel) :
    Sound (lane V r i F) ((s+1)*(s+2)) (band V i F (r-s) s start (span stage i (r-s) s)) := by
  have bound : span stage i (r-s) s ≤ s+1 := by unfold span; repeat' first | omega | split
  have aux (k : Nat) (hk : k ≤ s+1)
      (ht : band V i F (r-s) s start (min k (span stage i (r-s) s)) < sentinel) :
      Sound (lane V r i F) (address s k 0)
        (band V i F (r-s) s start (min k (span stage i (r-s) s))) := by
    induction k with
    | zero =>
      simp only [Nat.zero_min,band,address,Nat.mul_zero,Nat.add_zero] at ht ⊢
      exact base ht
    | succ k ih =>
      have a := lane_eq V r i F s k 0 hs hr (by omega) (by decide)
      have b := lane_eq V r i F s k 1 hs hr (by omega) (by decide)
      rw [show address s k 1 = address s k 0+1 by unfold address; omega] at b
      rw [show address s (k+1) 0 = address s k 0+2 by unfold address; omega]
      by_cases he : k < span stage i (r-s) s
      · rw [Nat.min_eq_left he] at ht ⊢
        rw [Nat.min_eq_left (Nat.le_of_lt he)] at ih
        rw [band] at ht ⊢
        split at ht
        next h =>
          rw [if_pos h]
          rw [Nat.blt_eq] at h
          exact (ih (by omega) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ht)).pair a b
            ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
        exact False.elim (Nat.lt_irrefl _ ht)
      · rw [Nat.min_eq_right (by omega)] at ht ⊢
        rw [Nat.min_eq_right (by omega)] at ih
        have skip : (stage = 0 ∧ 0 < r-s) ∨ (0 < stage ∧ 9 < k+i) ∨ (1 < stage ∧ 9 < r-s) := by
          unfold span at he
          repeat' first | omega | split at he
        rw [hv _ _ _ _ _ _ skip] at a b
        have z := (ih (by omega) ht).pair a b (by decide +kernel)
        simpa only [Nat.zero_shiftLeft,Nat.zero_add,Nat.add_zero] using z
  have e := aux (s+1) (by omega)
  rw [Nat.min_eq_right bound,show address s (s+1) 0 = (s+1)*(s+2) by
    unfold address; rw [Nat.succ_mul s,Nat.mul_succ s (s+1)]; omega] at e
  exact e ok

theorem diag_ok (stage : Nat) (V : Samples) (r i F s : Nat)
    (hv : SparseAt stage V) (hs : s ≤ min r 9 + 1) (ok : diag stage V r i F s < sentinel) :
    Sound (lane V r i F) (s*(s+1)) (diag stage V r i F s) := by
  induction s with
  | zero => exact ⟨rfl,fun j hj => by omega⟩
  | succ s ih =>
    rw [diag] at ok ⊢
    exact band_ok stage V r i F s _ (by omega) (by omega) hv (ih (by omega)) ok

def diagonal (stage : Nat) (V : Samples) (r i F : Nat) :=
  Flow.atNat r fun r => Flow.atNat i fun i => Flow.atNat F fun F =>
    diag stage V r i F (min r 9 + 1)

def small (stage : Nat) (V : Samples) (r i F : Nat) :=
  decide (diagonal stage V r i F < sentinel)

def get (x j : Nat) := Nat.land (Nat.shiftRight x (256*j)) (2^256-1)

theorem get_eq (x j : Nat) : get x j = Bits.part 256 x j :=
  Nat.and_two_pow_sub_one_eq_mod _ _

theorem diagonal_get (stage : Nat) (V : Samples) (l i g F G n t h : Nat) (hl : l ≤ 9)
    (hn : n ≤ l) (ht : t ≤ n) (hg : G+h ≤ 1) (hv : SparseAt stage V) (ok : small stage V (l+g) i F = true) :
    get (diagonal stage V (l+g) i F) (address (l-t) (l-n) (G+h)) =
      V (l-n) i (g+t) F (G+h) (n-t) := by
  have ad := addr_lt (l-t) (l-n) (G+h) (l+g) (by omega) (by omega) hg (by omega)
  have z : diagonal stage V (l+g) i F < sentinel := of_decide_eq_true ok
  simp only [diagonal,Flow.atNat_eq] at z ⊢
  have b := diag_ok stage V (l+g) i F _ hv (by omega) z
  rw [b.1,get_eq,pack_get _ _ _ b.2 ad]
  rw [lane_eq _ _ _ _ _ _ _ (by omega) (by omega) (by omega) hg,
    show l+g-(l-t) = g+t by omega,show l-t-(l-n) = n-t by omega]

#print axioms diagonal_get
end WarmCore.Intake.Light.Bulk
