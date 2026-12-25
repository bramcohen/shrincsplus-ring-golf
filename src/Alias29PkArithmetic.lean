import Alias29PkValues
import Alias29StartBase
/- Adapted from 2756 Match/Machine/PkMath, PkWords, PkCalls and S2795/Machine helpers. -/
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
theorem bv_ult_eq (a b : Word) : a.ult b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]
theorem rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha128 : a.toNat < 2 ^ 128 := lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb128 : b.toNat < 2 ^ 128 := lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have h1 : a.toNat * b.toNat < 2 ^ 128 := by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  rw [Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))

/-- Add the two halves, multiply by five, fold the carry, and subtract at most once. -/
def rootFold (n : Nat) : Nat :=
  let z := 5 * (n % 2^128 + n / 2^128)
  let t := z % 2^128 + z / 2^128
  if t < 2^128 - 1 then t else t - (2^128 - 1)

theorem rootFold_eq (n : Nat) (hn : n < 2^256) : rootFold n = 5 * (n % PK_MOD) := by
  let z := 5 * (n % 2^128 + n / 2^128)
  let t := z % 2^128 + z / 2^128
  have ht : t < 2 * (2^128 - 1) := by dsimp [t, z]; omega
  have he : t + (2^128 - 1) * (z / 2^128 + 5 * (n / 2^128)) = 5 * n := by
    dsimp [t, z]; omega
  have hm := congrArg (· % (2^128 - 1)) he
  rw [Nat.add_mul_mod_self_left, show 2^128 - 1 = 5 * PK_MOD from pk_r_mul_mod.symm,
    Nat.mul_mod_mul_left] at hm
  change (if t < 2^128 - 1 then t else t - (2^128 - 1)) = _
  rw [← hm, show 5 * PK_MOD = 2^128 - 1 from pk_r_mul_mod]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The factor on the upper limb is the residue of 2^45 modulo five. -/
def nodeResidue (n : Nat) : Nat :=
  (n % 2^64 / 2^19 + 2 * (n / 2^64 % 5)) % 5

theorem nodeResidue_eq (n : Nat) : nodeResidue n = n / 2^19 % 5 := by
  unfold nodeResidue
  have he : n / 2^19 = n % 2^64 / 2^19 + 2^45 * (n / 2^64) := by omega
  conv_rhs => rw [he, Nat.add_mod, Nat.mul_mod, show 2^45 % 5 = 2 by decide, ← Nat.add_mod]

theorem limb1 (x : Node) :
    (nodeLo1 x).toNat = x.toNat / 2^64 := by
  have := x.isLt
  rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

def rem5 (x : Word) := rv64_remu x 5#64
theorem rem5_nat (x : Word) : (rem5 x).toNat = x.toNat % 5 :=
  rv64_remu_toNat x 5#64 (by decide)

theorem residue_sum (a b : Node) :
    rem5 (((nodeLo0 a >>> 19) + (nodeLo0 b >>> 19)) +
      ((rem5 (nodeLo1 a) + rem5 (nodeLo1 b)) <<< 1)) =
      BitVec.ofNat 64 (pkSumOf a b) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt ((pkSumOf_lt a b).trans (by decide))]
  change _ = (a.toNat / 2^19 + b.toNat / 2^19) % 5
  conv_rhs => rw [Nat.add_mod, ← nodeResidue_eq, ← nodeResidue_eq]
  simp only [rem5_nat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, limb1 a, limb1 b,
    nodeLo0, BitVec.extractLsb'_toNat, pow_zero, Nat.div_one, nodeResidue]
  conv_rhs => rw [← Nat.add_mod]
  congr 1
  rw [Nat.mod_eq_of_lt (a := _ + _ / 2^19) (by omega),
    Nat.mod_eq_of_lt (a := _ % 5 + _ % 5) (by omega),
    Nat.mod_eq_of_lt (a := _ * 2^1) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
def carry (x y : Word) : Word := if (x + y).ult y then 1 else 0
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

theorem carry_eq (a b : Word) :
    (a+b).toNat + 2^64 * (carry a b).toNat = a.toNat + b.toNat ∧ (carry a b).toNat ≤ 1 := by
  simp only [carry, bv_ult_eq, decide_eq_true_eq, BitVec.toNat_add]
  have := a.isLt
  have := b.isLt
  split_ifs <;> simp only [BitVec.reduceToNat] <;> omega

theorem sum_halves (z : BitVec 256) :
    let a := z.extractLsb' 0 64
    let b := z.extractLsb' 64 64
    let c := z.extractLsb' 128 64
    let d := z.extractLsb' 192 64
    let l := a + c
    let h := b + d + carry a c
    let k := carry b d + carry (b+d) (carry a c)
    l.toNat + 2^64 * h.toNat + 2^128 * k.toNat = z.toNat % 2^128 + z.toNat / 2^128 := by
  intro a b c d l h k
  have splitZ : a.toNat + 2^64*b.toNat + (c.toNat + 2^64*d.toNat) =
      z.toNat % 2^128 + z.toNat / 2^128 := by
    have := z.isLt
    simp only [a,b,c,d,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    omega
  have A := carry_eq a c
  have B := carry_eq b d
  have C := carry_eq (b+d) (carry a c)
  dsimp only [l,h,k]
  rw [BitVec.toNat_add (carry b d), Nat.mod_eq_of_lt (by omega)]
  omega

theorem mul5_eq (a : Word) :
    (a*5#64).toNat + 2^64*(rv64_mulhu a 5#64).toNat = a.toNat * 5 ∧
    (rv64_mulhu a 5#64).toNat ≤ 4 := by
  rw [BitVec.toNat_mul, rv64_mulhu_toNat]
  have := a.isLt
  simp only [BitVec.reduceToNat]
  omega

theorem mul_halves (a b k : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 2 * 2^128) :
    let l := a * 5#64
    let h := b * 5#64 + rv64_mulhu a 5#64
    let t := k * 5#64 + rv64_mulhu b 5#64 + carry (b*5#64) (rv64_mulhu a 5#64)
    l.toNat + 2^64*h.toNat + 2^128*t.toNat = 5*n := by
  intro l h t
  have A := mul5_eq a
  have B := mul5_eq b
  have C := carry_eq (b*5#64) (rv64_mulhu a 5#64)
  dsimp only [l,h,t]
  have K : (k*5#64).toNat = k.toNat * 5 := by
    rw [BitVec.toNat_mul, show (5#64).toNat = 5 by rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add (_ + rv64_mulhu b 5#64), BitVec.toNat_add (k*5#64), K,
    Nat.mod_eq_of_lt (a := k.toNat * 5 + _) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem end_carry (a b k : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 10 * 2^128) :
    let l := a + k + carry b (carry a k)
    let h := b + carry a k
    let t := n % 2^128 + n / 2^128
    l.toNat + 2^64*h.toNat = t % 2^128 + t / 2^128 := by
  intro l h t
  have A := carry_eq a k
  have B := carry_eq b (carry a k)
  have := a.isLt
  have := b.isLt
  have hL := (a+k).isLt
  have hH := (b+carry a k).isLt
  have h1 : t = a.toNat + 2^64*b.toNat + k.toNat := by
    dsimp [t]
    have eq : n / 2^128 = k.toNat := by omega
    omega
  have h2 : t / 2^128 = (carry b (carry a k)).toNat := by omega
  dsimp only [l,h]
  rw [BitVec.toNat_add (a+k), Nat.mod_eq_of_lt (by omega)]
  omega

theorem test_max (a b : Word) :
    ((a &&& b) + 1#64 = 0#64) ↔ a.toNat + 2^64*b.toNat = 2^128-1 := by
  have e (x : Word) : x + 1#64 = 0#64 ↔ x = BitVec.allOnes 64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add, ← BitVec.toNat_inj (x := x)]
    have := x.isLt
    simp only [BitVec.toNat_allOnes, BitVec.reduceToNat]
    omega
  rw [e, BitVec.and_eq_allOnes_iff]
  have := a.isLt
  have := b.isLt
  simp only [← BitVec.toNat_inj, BitVec.toNat_allOnes]
  omega

theorem canonical (a b : Word) (z : BitVec 256)
    (hs : let n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
          let t := n % 2^128 + n / 2^128
          a.toNat + 2^64*b.toNat = t % 2^128 + t / 2^128) :
    if (a &&& b) + 1#64 = 0#64 then rootFold z.toNat = 0
    else a.toNat + 2^64*b.toNat = rootFold z.toNat := by
  simp only [test_max, rootFold] at *
  have := z.isLt
  split_ifs <;> omega

theorem pack_last (p : Node × Node) (z : BitVec 256) (a b : Word)
    (hab : a.toNat + 2^64*b.toNat = rootFold z.toNat) :
    let c := BitVec.ofNat 64 (pkSumOf p.1 p.2)
    a + c = (pkRootOf p z).extractLsb' 0 64 ∧
    b + carry a c = (pkRootOf p z).extractLsb' 64 64 := by
  intro c
  have hc : c.toNat = pkSumOf p.1 p.2 :=
    bv_ofNat_toNat_of_lt ((pkSumOf_lt ..).trans (by decide))
  have hp : (pkRootOf p z).toNat = c.toNat + rootFold z.toNat := by
    rw [hc,rootFold_eq _ z.isLt,pkRootOf_nat]
  have C := carry_eq a c
  have := (a+c).isLt
  have := (pkRootOf p z).isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · omega
  · rw [BitVec.toNat_add]; omega

#print axioms pack_last

end Alias29.Images.Pk
