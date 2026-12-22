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

def lane (V : Samples) (r i F j : Nat) :=
  let z := decode j
  if r < z.1 then 0 else V z.2.1 i (r-z.1) F z.2.2 (z.1-z.2.1)

def diagonal (V : Samples) (r i F : Nat) :=
  Flow.atNat r fun r => Flow.atNat i fun i => Flow.atNat F fun F =>
    pack (lane V r i F) 110

def small (V : Samples) (r i F : Nat) :=
  (List.range 110).all fun j => decide (lane V r i F j < width)

def get (x j : Nat) := Nat.land (Nat.shiftRight x (256*j)) (2^256-1)

theorem get_eq (x j : Nat) : get x j = Bits.part 256 x j :=
  Nat.and_two_pow_sub_one_eq_mod _ _

theorem diagonal_get (V : Samples) (l i g F G n t h : Nat) (hl : l ≤ 9)
    (hn : n ≤ l) (ht : t ≤ n) (hg : G+h ≤ 1) (ok : small V (l+g) i F = true) :
    get (diagonal V (l+g) i F) (address (l-t) (l-n) (G+h)) =
      V (l-n) i (g+t) F (G+h) (n-t) := by
  have a := address_ok (l-t) (l-n) (G+h) (by omega) (by omega) hg
  have b (j : Nat) (hj : j < 110) : lane V (l+g) i F j < width :=
    of_decide_eq_true (List.all_eq_true.mp ok j (List.mem_range.mpr hj))
  simp only [diagonal,Flow.atNat_eq,get_eq,pack_get _ _ _ b a.1,lane,a.2]
  rw [if_neg (by omega),show l+g-(l-t) = g+t by omega,show l-t-(l-n) = n-t by omega]

#print axioms diagonal_get
end WarmCore.Intake.Light.Bulk
