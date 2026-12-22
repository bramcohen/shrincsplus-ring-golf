import Uniform2754ChainWarmProofTraceBulkLimbs
namespace WarmCore.Intake.Light.Bulk
open Token
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

def ones (l : Nat) := Packet.units (l+l+1)
def high := 2^1023
def limit := 2^524

theorem ones_eq (l j : Nat) (hl : l ≤ 9) (hj : j ≤ l+l+1) : digitAt (ones l) j = 1 := by
  have all : ((List.range 10).all fun n =>
    (List.range (n+n+2)).all fun t => decide (digitAt (ones n) t = 1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all l
    (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))

theorem repeat_eq (l j w : Nat) (hl : l ≤ 9) (hj : j ≤ l+l+1) (hw : w < large) :
    digitAt (ones l * w) j = w := by
  rw [expand_digit _ _ _ hw (fun i hi => Nat.le_of_eq (ones_eq l i hl (by omega))),
    ones_eq l j hl hj,Nat.one_mul]

def bounded (l x : Nat) := (x &&& (ones l * (limit-1))) == x

theorem fee_lt (l x j : Nat) (hl : l ≤ 9) (hj : j ≤ l+l+1)
    (ok : bounded l x = true) : digitAt x j < limit := by
  have h := congrArg (fun y => digitAt y j) (beq_iff_eq.mp ok)
  rw [and_digit,repeat_eq _ _ _ hl hj (by decide +kernel)] at h
  exact Nat.lt_of_le_of_lt (h ▸ (Nat.and_le_right (n:=digitAt x j) (m:=limit-1)))
    (by decide +kernel)

def flags (l late x : Nat) := Bits.scale (x+ones l*(high-late)) (ones l) 1023
def keep (l late x : Nat) := x &&& (flags l late x * (large-1))

theorem flag_eq (l late x j : Nat) (hl : l ≤ 9) (hj : j ≤ l+l+1) (ht : late ≤ high)
    (ok : bounded l x = true) :
    digitAt (flags l late x) j = if digitAt x j < late then 0 else 1 := by
  have hh : high < large := by decide +kernel
  have hx := bounded_digit x j limit (fun i hi => fee_lt l x i hl (by omega) ok)
  have hu := bounded_digit (ones l*(high-late)) j (high+1) fun i hi => by
    rw [repeat_eq _ _ _ hl (by omega) (by omega)]
    omega
  have h := (hx.add hu).read (by decide +kernel)
  rw [repeat_eq _ _ _ hl hj (by omega)] at h
  have m : Bits.part 1024 (ones l) j = 2^(1024-1023)-1 := ones_eq l j hl hj
  unfold flags digitAt
  rw [Bits.fixed _ _ _ _ _ m,h]
  change (digitAt x j + (high-late)) / high = if digitAt x j < late then 0 else 1
  have e := fee_lt l x j hl hj ok
  have t : limit < high := by decide +kernel
  split
  · exact Nat.div_eq_of_lt (by omega)
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem keep_eq (l late x j : Nat) (hl : l ≤ 9) (hj : j ≤ l+l+1) (ht : late ≤ high)
    (ok : bounded l x = true) :
    digitAt (keep l late x) j = if digitAt x j < late then 0 else digitAt x j := by
  have b (i : Nat) (hi : i ≤ j) : digitAt (flags l late x) i ≤ 1 := by
    rw [flag_eq _ _ _ _ hl (by omega) ht ok]
    split <;> decide
  rw [keep,and_digit,expand_digit _ _ _ (Nat.sub_lt positive (by decide)) b,
    flag_eq _ _ _ _ hl hj ht ok]
  split
  · simp
  · rw [Nat.one_mul,masked]

#print axioms keep_eq
end WarmCore.Intake.Light.Bulk
