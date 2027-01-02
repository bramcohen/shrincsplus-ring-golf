/-! Pure-Init Base-90 `String → Nat` numeral codec and structural decode lemmas
for R3 source compression. Alphabet: ASCII `35..44` (`#`..`,`), `46..91` (`.`..`[`),
and `93..126` (`]`..`~`), 90 unescaped printable ASCII characters (skipping `"` = 34,
`-` = 45, and `\` = 92 so literals cannot contain comment delimiters).
Pure Init definitions with zero external imports. -/
set_option autoImplicit false

namespace Uniform2752.Base85

/-- Decode one Base-85 character (`35..44` → `0..9`, `46..91` → `10..55`, `93..121` → `56..84`). -/
def digit (c : Char) : Nat :=
  let v := c.val.toNat
  if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37

/-- Structural big-endian Base-90 accumulator over `List Char`. -/
def decodeGo (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => decodeGo (acc * 90 + digit c) cs

/-- Decode a Base-90 string literal to a `Nat`. -/
def decodeNat (s : String) : Nat :=
  decodeGo 0 s.toList

theorem digit_lt {c : Char} (hlo : 35 ≤ c.val.toNat) (hhi : c.val.toNat ≤ 126) :
    digit c < 90 := by
  unfold digit
  dsimp only
  split
  · omega
  · split <;> omega

theorem decodeGo_eq (acc : Nat) (cs : List Char) :
    decodeGo acc cs = acc * 90 ^ cs.length + decodeGo 0 cs := by
  induction cs generalizing acc with
  | nil => simp [decodeGo]
  | cons c cs ih =>
    simp only [decodeGo, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 90 + digit c), ih (digit c), Nat.pow_succ, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm 90 (90 ^ cs.length), Nat.add_assoc]

theorem decodeGo_append (acc : Nat) (xs ys : List Char) :
    decodeGo acc (xs ++ ys) = decodeGo acc xs * 90 ^ ys.length + decodeGo 0 ys := by
  induction xs generalizing acc with
  | nil => simpa [decodeGo] using decodeGo_eq acc ys
  | cons x xs ih =>
    simpa [decodeGo] using ih (acc * 90 + digit x)

/-- Encode one Base-90 digit `0..89` to its ASCII code point (`35..44`, `46..91`, or `93..126`). -/
def encCode (d : Nat) : Nat :=
  if d < 10 then d + 35 else if d < 56 then d + 36 else d + 37

theorem digit_ofNat_encCode {d : Nat} (hd : d < 90) :
    digit (Char.ofNat (encCode d)) = d := by
  have hlt : encCode d < 0xd800 := by
    unfold encCode; split; omega; split <;> omega
  have hv : (Char.ofNat (encCode d)).val.toNat = encCode d := by
    simp [Char.ofNat, Char.ofNatAux, Nat.isValidChar, hlt]
  unfold digit
  dsimp only
  rw [hv]
  unfold encCode
  split
  · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

#print axioms digit_lt
#print axioms decodeGo_eq
#print axioms decodeGo_append
#print axioms digit_ofNat_encCode

end Uniform2752.Base85

abbrev b85n : String → Nat := Uniform2752.Base85.decodeNat
abbrev q_ : String → Nat := Uniform2752.Base85.decodeNat
