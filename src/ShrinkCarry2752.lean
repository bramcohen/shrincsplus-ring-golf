namespace ShrinkCarry2752
set_option autoImplicit false
set_option exponentiation.threshold 1024

def marks (b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => marks b n ||| (1 <<< (b*(n+1)))

def fits (b n x y : Nat) : Bool :=
  decide (y ≤ x) && decide ((((x-y) ^^^ y ^^^ x) &&& marks b n) = 0)

theorem marked (b n j : Nat) (hj : j ≤ n) :
    (marks b n).testBit (b*j) = true := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp [marks]
  | succ n ih =>
    rw [marks,Nat.testBit_or]
    by_cases e : j = n+1
    · subst j
      simp [Nat.testBit_shiftLeft]
    · simp [ih (by omega)]

theorem carry (x y k : Nat)
    (h : (x ^^^ y ^^^ (x+y)).testBit k = false) :
    (x+y)/2^k = x/2^k + y/2^k := by
  rw [Nat.testBit_xor,Nat.testBit_xor] at h
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h
  rw [Nat.add_div (Nat.two_pow_pos k)] at h ⊢
  split at h <;> simp_all
  by_cases a : x / 2^k % 2 = 1 <;> by_cases b : y / 2^k % 2 = 1 <;>
    simp [a,b] at h <;> omega

theorem quotient (b n x y : Nat) (h : fits b n x y = true) (j : Nat) (hj : j ≤ n) :
    x/2^(b*j) = (x-y)/2^(b*j) + y/2^(b*j) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  have p := congrArg (fun t : Nat => t.testBit (b*j)) h.2
  simp only [Nat.testBit_and,marked b n j hj,Bool.and_true,Nat.zero_testBit] at p
  have e := Nat.sub_add_cancel h.1
  have t := carry (x-y) y (b*j) (by rw [e]; exact p)
  rw [e] at t
  exact t

def lane (b x j : Nat) := x / 2^(b*j) % 2^b

theorem splitLane (b x j : Nat) :
    lane b x j + 2^b * (x / 2^(b*(j+1))) = x / 2^(b*j) := by
  rw [lane,Nat.mul_add,Nat.mul_one,Nat.pow_add,← Nat.div_div_eq_div_mul]
  exact Nat.mod_add_div _ _

theorem fits_le (b n x y : Nat) (h : fits b n x y = true) (j : Nat) (hj : j < n) :
    lane b y j ≤ lane b x j := by
  have e := splitLane b x j
  rw [quotient b n x y h (j+1) hj, Nat.mul_add,quotient b n x y h j (Nat.le_of_lt hj)] at e
  have d := splitLane b (x-y) j
  have t := splitLane b y j
  omega

theorem lane_shift (b x j k : Nat) :
    lane b (x / 2^(b*k)) j = lane b x (k+j) := by
  rw [lane,lane,Nat.div_div_eq_div_mul,Nat.mul_add,Nat.pow_add]

theorem monotone48 (x : Nat)
    (h : fits 144 48 (x / 2^432) (x / 2^576) = true) (i : Nat) (hi : i < 48) :
    lane 144 x (i+4) ≤ lane 144 x (i+3) := by
  have t := fits_le 144 48 (x / 2^(144*3)) (x / 2^(144*4)) h i hi
  rw [lane_shift,lane_shift,Nat.add_comm 4,Nat.add_comm 3] at t
  exact t

#print axioms marked
#print axioms carry
#print axioms quotient
#print axioms splitLane
#print axioms fits_le
#print axioms lane_shift
#print axioms monotone48
end ShrinkCarry2752
