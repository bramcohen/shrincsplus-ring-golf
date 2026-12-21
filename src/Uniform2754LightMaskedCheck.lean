import Uniform2754LightSwar
/-!
UNTESTED (not built by the author).

The bit-mask form of the packed comparison, exactly as the kernel check of the q16 pilot computes it:
`Nat.beq (((right ||| guard) - (Z &&& vals)) &&& guard) guard` with `ones = mask (w*c) / mask w`,
`guard = ones <<< g`, `vals = ones * mask g`, lanes of `w` bits, guard bit `g`.  `masked_le` says that if the check holds,
`right = encode (2^w) c b` with every `b i < 2^g`, and the digits of `Z` at lanes `i < c` are below `2^g`, then
`Z / (2^w)^i % 2^w ≤ b i` for all `i < c`.  Auxiliary: bitwise and/or distribute over lanes (`land_encode`,
`lor_encode`), the lane digits of `Z` modulo `(2^w)^c` (`mod_encode`).  No `sorry`.
-/
namespace Uniform2754.LightMaskedCheck
open Finset Alias29.Radix Uniform2754.LightSwar

def mask (n : Nat) : Nat := (1 <<< n) - 1
def rep (bits n : Nat) : Nat := mask (bits * n) / mask bits

theorem land_block (m x y u v : Nat) (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    (x + 2 ^ m * u) &&& (y + 2 ^ m * v) = (x &&& y) + 2 ^ m * (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hxy : x &&& y < 2 ^ m := Nat.lt_of_le_of_lt Nat.and_le_left hx
  have e1 : x + 2 ^ m * u = 2 ^ m * u + x := Nat.add_comm _ _
  have e2 : y + 2 ^ m * v = 2 ^ m * v + y := Nat.add_comm _ _
  have e3 : (x &&& y) + 2 ^ m * (u &&& v) = 2 ^ m * (u &&& v) + (x &&& y) := Nat.add_comm _ _
  rw [e1, e2, e3, Nat.testBit_and, Nat.testBit_two_pow_mul_add u hx,
    Nat.testBit_two_pow_mul_add v hy, Nat.testBit_two_pow_mul_add (u &&& v) hxy]
  by_cases h : j < m
  · simp [h, Nat.testBit_and]
  · simp [h, Nat.testBit_and]

theorem lor_block (m x y u v : Nat) (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    (x + 2 ^ m * u) ||| (y + 2 ^ m * v) = (x ||| y) + 2 ^ m * (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hxy : x ||| y < 2 ^ m := Nat.or_lt_two_pow hx hy
  have e1 : x + 2 ^ m * u = 2 ^ m * u + x := Nat.add_comm _ _
  have e2 : y + 2 ^ m * v = 2 ^ m * v + y := Nat.add_comm _ _
  have e3 : (x ||| y) + 2 ^ m * (u ||| v) = 2 ^ m * (u ||| v) + (x ||| y) := Nat.add_comm _ _
  rw [e1, e2, e3, Nat.testBit_or, Nat.testBit_two_pow_mul_add u hx,
    Nat.testBit_two_pow_mul_add v hy, Nat.testBit_two_pow_mul_add (u ||| v) hxy]
  by_cases h : j < m
  · simp [h, Nat.testBit_or]
  · simp [h, Nat.testBit_or]

theorem encode_lt (R n : Nat) (a : Nat → Nat) (ha : ∀ i, i < n → a i < R) :
    encode R n a < R ^ n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h1 := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    have h2 := ha n (Nat.lt_succ_self n)
    have h3 : (a n + 1) * R ^ n ≤ R * R ^ n := Nat.mul_le_mul_right _ h2
    have e : encode R (n + 1) a = encode R n a + a n * R ^ n := by
      unfold encode; rw [Finset.sum_range_succ]
    rw [e, pow_succ]
    calc encode R n a + a n * R ^ n < R ^ n + a n * R ^ n := Nat.add_lt_add_right h1 _
      _ = (a n + 1) * R ^ n := by ring
      _ ≤ R * R ^ n := h3
      _ = R ^ n * R := by ring

theorem encode_succ_pow (m c : Nat) (f : Nat → Nat) :
    encode (2 ^ m) (c + 1) f = encode (2 ^ m) c f + 2 ^ (m * c) * f c := by
  have hp : (2 ^ m) ^ c = 2 ^ (m * c) := (pow_mul 2 m c).symm
  unfold encode
  rw [Finset.sum_range_succ, ← hp]
  ring

theorem land_encode (m c : Nat) (a b : Nat → Nat) (ha : ∀ i, i < c → a i < 2 ^ m)
    (hb : ∀ i, i < c → b i < 2 ^ m) :
    encode (2 ^ m) c a &&& encode (2 ^ m) c b = encode (2 ^ m) c (fun i => a i &&& b i) := by
  induction c with
  | zero => simp [encode]
  | succ c ih =>
    have ha' : ∀ i, i < c → a i < 2 ^ m := fun i hi => ha i (Nat.lt_succ_of_lt hi)
    have hb' : ∀ i, i < c → b i < 2 ^ m := fun i hi => hb i (Nat.lt_succ_of_lt hi)
    have hlo := encode_lt (2 ^ m) c a ha'
    have hlo2 := encode_lt (2 ^ m) c b hb'
    have hp : (2 ^ m) ^ c = 2 ^ (m * c) := (pow_mul 2 m c).symm
    rw [hp] at hlo hlo2
    rw [encode_succ_pow, encode_succ_pow, encode_succ_pow, land_block (m * c) _ _ _ _ hlo hlo2,
      ih ha' hb']

theorem lor_encode (m c : Nat) (a b : Nat → Nat) (ha : ∀ i, i < c → a i < 2 ^ m)
    (hb : ∀ i, i < c → b i < 2 ^ m) :
    encode (2 ^ m) c a ||| encode (2 ^ m) c b = encode (2 ^ m) c (fun i => a i ||| b i) := by
  induction c with
  | zero => simp [encode]
  | succ c ih =>
    have ha' : ∀ i, i < c → a i < 2 ^ m := fun i hi => ha i (Nat.lt_succ_of_lt hi)
    have hb' : ∀ i, i < c → b i < 2 ^ m := fun i hi => hb i (Nat.lt_succ_of_lt hi)
    have hlo := encode_lt (2 ^ m) c a ha'
    have hlo2 := encode_lt (2 ^ m) c b hb'
    have hp : (2 ^ m) ^ c = 2 ^ (m * c) := (pow_mul 2 m c).symm
    rw [hp] at hlo hlo2
    rw [encode_succ_pow, encode_succ_pow, encode_succ_pow, lor_block (m * c) _ _ _ _ hlo hlo2,
      ih ha' hb']

theorem mod_encode (m c Z : Nat) :
    Z % (2 ^ m) ^ c = encode (2 ^ m) c (fun i => Z / (2 ^ m) ^ i % 2 ^ m) := by
  induction c with
  | zero => simp [encode, pow_zero, Nat.mod_one]
  | succ c ih =>
    have e : encode (2 ^ m) (c + 1) (fun i => Z / (2 ^ m) ^ i % 2 ^ m) =
        encode (2 ^ m) c (fun i => Z / (2 ^ m) ^ i % 2 ^ m) + (2 ^ m) ^ c * (Z / (2 ^ m) ^ c % 2 ^ m) := by
      unfold encode
      rw [Finset.sum_range_succ]
      ring
    rw [e, ← ih, pow_succ, Nat.mod_mul]

theorem enc_scale (R c k : Nat) (f : Nat → Nat) :
    encode R c (fun i => k * f i) = k * encode R c f := by
  unfold encode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem rep_eq (w c : Nat) (hw : 1 ≤ w) : rep w c = encode (2 ^ w) c (fun _ => 1) := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have := Nat.geomSum_eq h2 c
  unfold rep mask
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul]
  simp only [encode, one_mul]
  exact this.symm

theorem masked_le (w g c Z r ones guard vals : Nat) (b : Nat → Nat) (hg : g + 1 ≤ w)
    (hones : ones = rep w c) (hguard : guard = ones <<< g) (hvals : vals = ones * mask g)
    (hb : ∀ i, i < c → b i < 2 ^ g) (hr : r = encode (2 ^ w) c b)
    (h : Nat.beq (((r ||| guard) - (Z &&& vals)) &&& guard) guard = true) :
    ∀ i, i < c → Z / (2 ^ w) ^ i % 2 ^ w % 2 ^ g ≤ b i := by
  have hw : 1 ≤ w := by omega
  have hHR : 2 * 2 ^ g ≤ 2 ^ w := by
    calc 2 * 2 ^ g = 2 ^ (g + 1) := by ring
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hg
  have hgpos : 0 < 2 ^ g := by positivity
  have hR : 0 < 2 ^ w := by omega
  set H := 2 ^ g with hH
  set R := 2 ^ w with hRdef
  -- lane forms of the constants
  have hones' : ones = encode R c (fun _ => 1) := by rw [hones, rep_eq w c hw]
  have hguard' : guard = encode R c (fun _ => H) := by
    have := enc_scale R c H (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hguard, hones', Nat.shiftLeft_eq, Nat.mul_comm]
  have hmask : mask g = H - 1 := by simp [mask, Nat.shiftLeft_eq, hH]
  have hvals' : vals = encode R c (fun _ => H - 1) := by
    have := enc_scale R c (H - 1) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hvals, hones', hmask, Nat.mul_comm]
  have hz : ∀ i, i < c → Z / R ^ i % R < R := fun i _ => Nat.mod_lt _ hR
  have hHm : H - 1 < R := by omega
  -- the masked left side
  have hZsplit : Z = Z % (2 ^ w) ^ c + (2 ^ w) ^ c * (Z / (2 ^ w) ^ c) := (Nat.mod_add_div _ _).symm
  have hlt : encode R c (fun _ => H - 1) < 2 ^ (w * c) := by
    have := encode_lt R c (fun _ => H - 1) (fun _ _ => hHm)
    rwa [hRdef, ← pow_mul] at this
  have hlt2 : Z % (2 ^ w) ^ c < 2 ^ (w * c) := by
    rw [pow_mul] ; exact Nat.mod_lt _ (by positivity)
  have hleft : Z &&& vals = encode R c (fun i => (Z / R ^ i % R) &&& (H - 1)) := by
    have e1 : Z = Z % (2 ^ w) ^ c + 2 ^ (w * c) * (Z / (2 ^ w) ^ c) := by
      rw [pow_mul]
      exact hZsplit
    have e2 : vals = encode R c (fun _ => H - 1) + 2 ^ (w * c) * 0 := by rw [hvals']; simp
    rw [e2]
    conv_lhs => rw [e1]
    rw [land_block (w * c) _ _ _ _ hlt2 hlt, mod_encode w c Z, land_encode w c _ _ hz (fun _ _ => hHm)]
    simp only [Nat.and_zero, Nat.mul_zero, Nat.add_zero]
    try rfl
  have hand : ∀ i, (Z / R ^ i % R) &&& (H - 1) = Z / R ^ i % R % H := by
    intro i
    have := Nat.and_two_pow_sub_one_eq_mod (Z / R ^ i % R) g
    rw [← hH] at this
    exact this
  have hleft3 : Z &&& vals = encode R c (fun i => Z / R ^ i % R % H) := by
    rw [hleft]
    unfold encode
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [hand i]
  -- the or with guard is an addition
  have hor : r ||| guard = encode R c b + encode R c (fun _ => H) := by
    rw [hr, hguard', lor_encode w c b (fun _ => H) (fun i hi => Nat.lt_of_lt_of_le (hb i hi) (by omega))
      (fun _ _ => by omega), ← encode_add]
    unfold encode
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbi := hb i (Finset.mem_range.mp hi)
    have := lor_block g (b i) 0 0 1 hbi hgpos
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.or_zero, Nat.zero_or, Nat.mul_one] at this
    rw [← hH] at this
    beta_reduce
    rw [this]
  -- subtract
  have hsub : (r ||| guard) - (Z &&& vals) =
      encode R c (fun i => b i + H - Z / R ^ i % R % H) := by
    rw [hor, hleft3]
    exact swar_sub R H c (fun i => Z / R ^ i % R % H) b (fun i _ => Nat.mod_lt _ hgpos)
  have hx : ∀ i, i < c → b i + H - Z / R ^ i % R % H < R := by
    intro i hi; have := hb i hi; omega
  have hland := land_encode w c (fun i => b i + H - Z / R ^ i % R % H) (fun _ => H) hx (fun _ _ => by omega)
  rw [hsub, hguard', hland] at h
  have heq : encode R c (fun i => (b i + H - Z / R ^ i % R % H) &&& H) = encode R c (fun _ => H) :=
    Nat.eq_of_beq_eq_true h
  intro i hi
  have hxi : (b i + H - Z / R ^ i % R % H) &&& H = H := by
    have h1 : unpack R (encode R c (fun i => (b i + H - Z / R ^ i % R % H) &&& H)) i =
        unpack R (encode R c (fun _ => H)) i := by rw [heq]
    rw [extract R hR c _ (fun n hn => Nat.lt_of_le_of_lt Nat.and_le_left (hx n hn)) i hi,
      extract R hR c _ (fun _ _ => by omega) i hi] at h1
    exact h1
  have hle : H ≤ b i + H - Z / R ^ i % R % H := by
    calc H = (b i + H - Z / R ^ i % R % H) &&& H := hxi.symm
      _ ≤ b i + H - Z / R ^ i % R % H := Nat.and_le_left
  omega

#print axioms land_encode
#print axioms masked_le
end Uniform2754.LightMaskedCheck
