import LeafMadd2752
import Alias29TreeMul

/-! Arithmetic of the RV64 partial products and their carries. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

/-- Little-endian triples used both for the accumulator and coefficient slots. -/
def encode (a : Nat) : Triple :=
  (BitVec.ofNat 64 a, BitVec.ofNat 64 (a / 2^64), BitVec.ofNat 64 (a / 2^128))

def value (a : Triple) : Nat := a.1.toNat + 2^64 * a.2.1.toNat + 2^128 * a.2.2.toNat

theorem encode_value (a : Triple) : encode (value a) = a := by
  rcases a with ⟨a,b,c⟩
  have := a.isLt
  have := b.isLt
  have := c.isLt
  simp only [value, encode, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega

theorem value_encode {a : Nat} (ha : a < 2^192) : value (encode a) = a := by
  simp only [value, encode, BitVec.toNat_ofNat]
  omega

def overflow (sum y : Word) : Word := if sum.ult y then 1 else 0

theorem add_exact (a b : Word) :
    (a+b).toNat + 2^64 * (overflow (a+b) b).toNat = a.toNat + b.toNat ∧
    (overflow (a+b) b).toNat ≤ 1 := by
  have := a.isLt
  have := b.isLt
  rw [overflow, sltu_toNat, BitVec.toNat_add]
  split <;> omega

private theorem mul_exact (a b : Word) :
    (a*b).toNat + 2^64 * (rv64_mulhu a b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Pk.rv64_mulhu_toNat]
  omega

/-- No discarded high carry for a product fitting in three words. -/
theorem product_exact (a b : Triple) (x : Word) (hx : x.toNat ≤ 2^32)
    (fit : value a * x.toNat + value b < 2^192) :
    value (product a x b) = value a * x.toNat + value b := by
  rcases b with ⟨d,e,f⟩
  rcases a with ⟨a,b,c⟩
  simp only [value, Nat.add_mul, Nat.mul_assoc] at fit ⊢
  have bound := Nat.mul_le_mul (show a.toNat ≤ 2^64-1 by have := a.isLt; omega) hx
  have h0 := mul_exact a x
  have h1 := mul_exact b x
  have h2 := mul_exact c x
  have ca := add_exact (a*x) d
  have cb := add_exact (b*x) e
  let up := rv64_mulhu a x + overflow (a*x+d) d
  have hu : up.toNat = (rv64_mulhu a x).toNat + (overflow (a*x+d) d).toNat := by
    unfold up
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have cc := add_exact (b*x+e) up
  let top := c*x + rv64_mulhu b x + f + overflow (b*x+e) e + overflow (b*x+e+up) up
  change (a*x+d).toNat + 2^64 * (b*x+e+up).toNat + 2^128 * top.toNat = _
  have hw := (a*x+d).isLt
  have hm := (b*x+e+up).isLt
  have hh : top.toNat = (c*x).toNat + (rv64_mulhu b x).toNat + f.toNat +
      (overflow (b*x+e) e).toNat + (overflow (b*x+e+up) up).toNat := by
    unfold top
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add]
    omega
  rw [hh]
  omega

end Alias29.U2752.LeafPoly

/-! Natural quotient and remainder for the two HT3 multiply-add paths. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

private theorem add_pair (w h y : Word) (hh : h.toNat < 2^63) :
    (w+y).toNat + 2^64 * (h + overflow (w+y) y).toNat =
    w.toNat + 2^64 * h.toNat + y.toNat := by
  have := add_exact w y
  rw [BitVec.toNat_add h, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pack (lo mid r : Word) (hr : r.toNat < 131) :
    value (lo, mid + (r <<< 57), (r + (mid >>> 57)) >>> 7) =
      lo.toNat + 2^64 * mid.toNat + 2^121 * r.toNat := by
  have := mid.isLt
  have := r.isLt
  simp only [value, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem high_part (w h u : Word) (hu : u.toNat < 2^33) :
    (u <<< 7 ||| h >>> 57).toNat = value (w,h,u) / 2^121 := by
  have := w.isLt
  simp only [or57 u h hu, value]
  omega

private theorem delta_nat (q : Word) (hq : q.toNat < 2^40) :
    ((q <<< 5) + q).toNat = 33*q.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem branch_value (lo mid next extra q r : Word) (V S : Nat)
    (hr : r.toNat < 131) (hs : S / 2^121 ≤ 131)
    (hq : q.toNat = V / 2^121 / 131)
    (sum : lo.toNat + 2^64 * mid.toNat + 2^121 * r.toNat + 33 = S)
    (test : next.toNat + 2^64 * extra.toNat + 2^121 * r.toNat = S)
    (keep : S / 2^121 < 131 → V/P_F = V / 2^121 / 131 ∧ V%P_F = S-33)
    (inc : ¬ S / 2^121 < 131 → V/P_F = V / 2^121 / 131 + 1 ∧ V%P_F = S-131*2^121) :
    (if ((extra >>> 57) + r).ult 131 then
      (q, lo, mid + (r <<< 57), (r + (mid >>> 57)) >>> 7)
    else (q + 1, next, extra <<< 7 >>> 7, 0)) =
    (BitVec.ofNat 64 (V/P_F), encode (V%P_F)) := by
  have hn := next.isLt
  have bound : ((extra >>> 57) + r).toNat = S / 2^121 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [BitVec.ult, decide_eq_true_eq, bound, show (131 : Word).toNat = 131 from rfl]
  split
  next h =>
    obtain ⟨a,b⟩ := keep h
    rw [a, ← hq, BitVec.ofNat_toNat]
    refine Prod.ext rfl ?_
    apply (encode_value _).symm.trans
    apply congrArg encode
    rw [pack lo mid r hr, b]
    omega
  next h =>
    obtain ⟨a,b⟩ := inc h
    rw [a, ← hq, BitVec.ofNat_add, BitVec.ofNat_toNat]
    refine Prod.ext rfl ?_
    apply (encode_value _).symm.trans
    apply congrArg encode
    simp only [value, show (extra <<< 7 >>> 7).toNat = extra.toNat % 2^57 from
      bv_shl_shr_toNat extra 7 (by decide), show (0 : Word).toNat = 0 from rfl, b]
    omega

theorem reduce_exact (a : Triple) (fit : value a < P_F * 2^32) :
    reduce a 131 = (BitVec.ofNat 64 (value a / P_F), encode (value a % P_F)) := by
  rcases a with ⟨w,h,u⟩
  let V := value (w,h,u)
  obtain ⟨hH,hS,keep,inc⟩ := mm_math V fit
  let upper := u <<< 7 ||| h >>> 57
  let q := rv64_divu upper 131
  let r := rv64_remu upper 131
  let y := (q <<< 5) + q
  let low := h <<< 7 >>> 7
  let lo := w+y
  let mid := low + overflow lo y
  let next := lo+33
  let extra := mid + overflow next lo
  have hu : u.toNat < 2^33 := by
    simp only [value, P_F] at fit
    omega
  have upper_nat : upper.toNat = V / 2^121 := high_part w h u hu
  have hq : q.toNat = V / 2^121 / 131 := by
    unfold q
    rw [rv64_divu_toNat _ _ (by decide), upper_nat]
    rfl
  have hr : r.toNat = V / 2^121 % 131 := by
    unfold r
    rw [rv64_remu_toNat _ _ (by decide), upper_nat]
    rfl
  have low_nat : low.toNat = h.toNat % 2^57 := bv_shl_shr_toNat h 7 (by decide)
  have bottom : w.toNat + 2^64 * low.toNat = V % 2^121 := by
    have := w.isLt
    simp only [V, value, low_nat]
    omega
  have hy : y.toNat = 33 * (V / 2^121 / 131) := (delta_nat q (by omega)).trans (by rw [hq])
  have pair : lo.toNat + 2^64 * mid.toNat = V % 2^121 + 33 * (V / 2^121 / 131) := by
    exact (add_pair w low y (by omega)).trans (by rw [bottom,hy])
  have check : next.toNat + 2^64 * extra.toNat = lo.toNat + 2^64 * mid.toNat + 33 := by
    have p := add_pair 33 mid lo (by omega)
    rw [BitVec.add_comm 33 lo, show (33 : Word).toNat = 33 from rfl] at p
    exact p.trans (by omega)
  apply branch_value lo mid next extra q r V _ (by omega) hS hq _ _ keep inc
  · rw [pair,hr]
    omega
  · rw [check,pair,hr]
    omega

/-- The multiplier is either a chain argument below 2^32 or the long-division
radix itself. At the radix the addend must be a single 32-bit limb. -/
theorem madd_exact {a b x : Nat} (ha : a < P_F) (hb : b < P_F) (hx : x ≤ 2^32)
    (endpt : x = 2^32 → b < 2^32) :
    madd (encode a) (BitVec.ofNat 64 x) (encode b) 131 =
    (BitVec.ofNat 64 ((a*x+b)/P_F), encode ((a*x+b)%P_F)) := by
  have fit : a*x+b < P_F * 2^32 := by
    by_cases e : x = 2^32
    · have := endpt e
      rw [e]
      simp only [P_F] at *
      omega
    · have := Nat.mul_le_mul (show a ≤ P_F - 1 by omega) (show x ≤ 2^32-1 by omega)
      simp only [P_F] at *
      omega
  have top : P_F*2^32 < 2^192 := by decide
  have nx : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by omega)
  have val : value (encode a) * (BitVec.ofNat 64 x).toNat + value (encode b) = a*x+b := by
    have : P_F < 2^192 := by decide
    rw [value_encode (by omega), value_encode (by omega), nx]
  have fit' := val.trans_lt (lt_trans fit top)
  have eq := product_exact (encode a) (encode b) (BitVec.ofNat 64 x)
    (nx.trans_le hx) fit'
  rw [val] at eq
  exact (reduce_exact _ (eq.trans_lt fit)).trans (by rw [eq])

end Alias29.U2752.LeafPoly
