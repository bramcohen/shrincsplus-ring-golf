import Alias29TreeField
namespace Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
open ShrincsGolf
open _root_.Alias29.Images
open scoped Classical
noncomputable section
set_option maxHeartbeats 65000
set_option maxRecDepth 580
set_option exponentiation.threshold 10000
abbrev Private := BitVec 128
def low (sk : SecretKey) := BitVec.ofNat 128 sk.toNat
def replaceLow (sk : SecretKey) (p : Private) : SecretKey :=
  BitVec.ofNat 256 (sk.toNat / 2^128 * 2^128 + p.toNat)
theorem fit {k a b : ℕ} (e : a < k*k) (t : b < k) : a/k*k+b < k*k := by
  have u := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt t)).mpr e
  have e' := Nat.mul_le_mul_right k (Nat.succ_le_of_lt u)
  rw [Nat.succ_mul] at e'
  exact lt_of_lt_of_le (Nat.add_lt_add_left t _) e'
theorem replace_nat (sk : SecretKey) (p : Private) :
    (replaceLow sk p).toNat = sk.toNat / 2^128 * 2^128 + p.toNat := by
  rw [replaceLow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have u : sk.toNat < 2^256 := sk.isLt
  have v : p.toNat < 2^128 := p.isLt
  exact fit (k := 2^128) u v
theorem lower {k b : ℕ} (a : ℕ) (t : b < k) : (a/k*k+b)%k = b := by
  rw [Nat.mul_comm _ k, Nat.mul_add_mod, Nat.mod_eq_of_lt t]
theorem upper {k b : ℕ} (a : ℕ) (t : b < k) : (a/k*k+b)/k = a/k := by
  rw [Nat.mul_comm _ k, Nat.mul_add_div (Nat.zero_lt_of_lt t),Nat.div_eq_of_lt t,Nat.add_zero]
theorem undo {k b : ℕ} (a : ℕ) (t : b < k) : (a/k*k+b)/k*k + a%k = a := by
  rw [upper _ t,Nat.mul_comm _ k,Nat.div_add_mod]
theorem low_new (sk : SecretKey) (p : Private) : low (replaceLow sk p) = p := by
  apply BitVec.eq_of_toNat_eq
  rw [low,BitVec.toNat_ofNat,replace_nat]
  exact lower sk.toNat p.isLt
theorem extract_same {n k : Nat} (x y : BitVec n) (e : x.toNat / 2^k = y.toNat / 2^k) :
    x.extractLsb' k k = y.extractLsb' k k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,e]
theorem high_new (sk : SecretKey) (p : Private) : Tree.seed128 (replaceLow sk p) = Tree.seed128 sk :=
  extract_same (k:=128) (replaceLow sk p) sk
    ((congrArg (fun x : Nat => x / 2^128) (replace_nat sk p)).trans (upper sk.toNat p.isLt))
#print axioms high_new
end
end Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
