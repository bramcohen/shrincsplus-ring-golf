import Short2755

namespace Short2755.Wire
open ShrincsGolfCandidate.S2795.FracCodec
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 50000

def bytes : Nat → Nat → List (Fin 256)
  | 0, _ => []
  | n+1, v => ⟨v % 256, Nat.mod_lt _ (by decide)⟩ :: bytes n (v / 256)

def readLE : List (Fin 256) → Nat
  | [] => 0
  | b :: bs => b.val + 256 * readLE bs

theorem length_bytes (n v : Nat) : (bytes n v).length = n := by
  induction n generalizing v <;> simp [bytes, *]

theorem read_bytes (n v : Nat) (h : v < 256 ^ n) : readLE (bytes n v) = v := by
  induction n generalizing v with
  | zero => simp at h; subst v; rfl
  | succ n ih =>
    rw [pow_succ] at h
    rw [bytes, readLE, ih _ (by omega)]
    exact Nat.mod_add_div _ _

def put (i x : Nat) (xs : List Nat) := xs.take i ++ x :: xs.drop i
def popDigit (i : Nat) (xs : List Nat) := (xs.getD i 0, xs.take i ++ xs.drop (i+1))

theorem pop_put {i : Nat} {xs : List Nat} (hi : i ≤ xs.length) (x : Nat) :
    popDigit i (put i x xs) = (x, xs) := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons y ys =>
      have e := ih (xs := ys) (by simpa using hi)
      exact congrArg (fun p : Nat × List Nat => (p.1, y :: p.2)) e

def lowRad : List Nat :=
  List.replicate 133 (2^120) ++ [2^4114,16,4] ++
  List.replicate 4 (2^104) ++ [2^80,2^88,2^128]

theorem lowSize : lowRad.prod = 256^2599 := by decide +kernel

/-- The unsalted low digits are 133 chain lows, path stream, middle pair,
four carry lows, top low and middle low. The unsalted high digits are
five nonces, top high, four carry highs, middle high, 133 chain highs
and 36 remaining highs. -/
structure Fields where
  low : List Nat
  high : List Nat
  r : Nat

def lows (f : Fields) :=
  put 141 (f.r % 2^88) (put 134 (f.r / 2^88 % 16) f.low)
def highs (f : Fields) := [0,0,0,0] ++ put 11 (f.r / 2^92) f.high

def restore (lo hi : List Nat) : Fields :=
  let a := popDigit 141 lo
  let b := popDigit 134 a.2
  let c := popDigit 11 (hi.drop 4)
  ⟨b.2, c.2, a.1 + b.1 * 2^88 + c.1 * 2^92⟩

theorem put_length (i x : Nat) (xs : List Nat) :
    (put i x xs).length = xs.length + 1 := by
  simp [put]; omega

theorem restore_ok (f : Fields) (hr : f.r < 2^93)
    (hl : valid lowRad (lows f) = true) (hh : valid tail (highs f) = true) :
    restore (lows f) (highs f) = f := by
  have l := valid_length hl
  have h := valid_length hh
  rw [show lowRad.length = 143 by decide +kernel, lows, put_length, put_length] at l
  rw [show tail.length = 185 by decide +kernel, highs, List.length_append, put_length,
      show [0,0,0,0].length = 4 by rfl] at h
  unfold restore lows highs
  rw [pop_put (by rw [put_length]; omega)]
  change Fields.mk (popDigit 134 (put 134 _ f.low)).2
    (popDigit 11 (put 11 _ f.high)).2 _ = f
  rw [pop_put (by omega), pop_put (by omega)]
  change Fields.mk f.low f.high (f.r % 2^88 + f.r / 2^88 % 16 * 2^88 + (popDigit 11 (put 11 (f.r / 2^92) f.high)).1 * 2^92) = f
  rw [pop_put (by omega)]
  exact congrArg (Fields.mk f.low f.high) (salt f.r hr).1

def pack (f : Fields) := bytes 2755
  (encode lowRad (lows f) + 256^2599 * encode tail (highs f))

def unpack (bs : List (Fin 256)) : Option Fields :=
  if bs.length = 2755 then
    let v := readLE bs
    (decodeChecked tail (v / 256^2599)).map
      (restore (decode lowRad (v % 256^2599)))
  else none

theorem join_lt {a b m n : Nat} (ha : a < m) (hb : b < n) :
    a + m * b < m * n := by
  calc
    _ < m + m * b := Nat.add_lt_add_right ha _
    _ = m * (b+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left m hb

theorem roundtrip (f : Fields) (hr : f.r < 2^93)
    (hl : valid lowRad (lows f) = true) (hh : valid tail (highs f) = true) :
    (pack f).length = 2755 ∧ unpack (pack f) = some f := by
  have hlen : (pack f).length = 2755 := length_bytes _ _
  refine ⟨hlen, ?_⟩
  have ha := encode_lt hl
  rw [lowSize] at ha
  obtain ⟨hb, hd⟩ := packed hh
  rw [show 2^1248 = (256:Nat)^156 by decide +kernel] at hb
  have bound := join_lt ha hb
  rw [← pow_add] at bound
  rw [unpack, if_pos hlen, pack]
  dsimp only
  rw [read_bytes _ _ bound, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha, zero_add, hd, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha, decode_encode hl, Option.map_some, restore_ok f hr hl hh]

#print axioms roundtrip

def lowFields : List Nat :=
  List.replicate 133 (2^120) ++ [2^4114,4] ++
  List.replicate 4 (2^104) ++ [2^80,2^128]

def highFields : List Nat :=
  [10,9,10,12,422,505,91,79,91,79,8,133] ++ List.replicate 168 130

theorem put_valid {xs rs : List Nat} {x r : Nat} (i : Nat)
    (h : valid rs xs = true) (hx : x < r) :
    valid (put i r rs) (put i x xs) = true := by
  induction i generalizing xs rs with
  | zero => exact valid_cons.mpr ⟨hx, h⟩
  | succ i ih =>
    cases rs with
    | nil =>
      obtain rfl := List.eq_nil_of_length_eq_zero (valid_length h)
      exact valid_cons.mpr ⟨hx, h⟩
    | cons a rs =>
      cases xs with
      | nil => simp [valid] at h
      | cons b xs =>
        obtain ⟨hb, ht⟩ := valid_cons.mp h
        exact valid_cons.mpr ⟨hb, ih ht⟩

/-- Any valid split field record works with every 93-bit salt. -/
theorem all_salts (f : Fields) (hr : f.r < 2^93)
    (hl : valid lowFields f.low = true) (hh : valid highFields f.high = true) :
    (pack f).length = 2755 ∧ unpack (pack f) = some f := by
  apply roundtrip f hr
  · rw [show lowRad = put 141 (2^88) (put 134 16 lowFields) by decide +kernel]
    exact put_valid 141 (put_valid 134 hl (Nat.mod_lt _ (by decide)))
      (Nat.mod_lt _ (by decide))
  · rw [show tail = 1 :: 1 :: 1 :: 1 :: put 11 2 highFields by decide +kernel]
    have h := put_valid 11 hh (salt f.r hr).2
    exact valid_cons.mpr ⟨Nat.zero_lt_one, valid_cons.mpr ⟨Nat.zero_lt_one,
      valid_cons.mpr ⟨Nat.zero_lt_one, valid_cons.mpr ⟨Nat.zero_lt_one, h⟩⟩⟩⟩

#print axioms all_salts

/-- The two low salt slices start at bits 20074 and 20576.
The top bit is digit 11 in the unpadded tail after byte 2599. -/
theorem salt_offsets :
    (lowRad.take 134).prod = 2^20074 ∧ lowRad[134]? = some 16 ∧
    (lowRad.take 141).prod = 2^20576 ∧ lowRad[141]? = some (2^88) ∧
    (tail.drop 4)[11]? = some 2 ∧ (tail.take 4).prod = 1 := by decide +kernel

end Short2755.Wire
