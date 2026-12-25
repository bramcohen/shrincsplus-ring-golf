import Uniform2752UnrankWords

/-! Select the left sum from double-word products, then divide the
remaining rank by the right count using one-word shifts, additions,
comparisons and subtractions. The divisor is nonzero for every valid
rank, including when the scan defaults to the final bucket. -/

namespace Uniform2752.Rank.WordScan
open Uniform2753.CountScreen Finset
set_option autoImplicit false

def lowBit (x : W) : W := (x.extractLsb' 0 1).setWidth 64

/-- Start with the high word as remainder and bring down the low bits
most significant first. -/
def divide (d hi : W) : ℕ → W → W × W
  | 0, _ => (0,hi)
  | k+1, lo =>
    let p := divide d hi k (lo >>> 1)
    let r := p.2 + p.2 + lowBit lo
    if r < d then (p.1+p.1,r) else (p.1+p.1+1,r-d)

theorem divide_spec (d hi : W) (k : ℕ) (lo : W) (small : d.toNat < 2^58)
    (top : hi.toNat < d.toNat) (bits : k ≤ 64) (bottom : lo.toNat < 2^k) :
    let p := divide d hi k lo
    p.2.toNat + d.toNat * p.1.toNat = hi.toNat * 2^k + lo.toNat ∧
      p.2.toNat < d.toNat ∧ p.1.toNat < 2^k := by
  induction k generalizing lo with
  | zero =>
    have z : lo.toNat = 0 := by omega
    simp [divide, z, top]
  | succ k ih =>
    let p := divide d hi k (lo >>> 1)
    let t := p.2 + p.2 + lowBit lo
    have shifted : (lo >>> 1).toNat = lo.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have bit : (lowBit lo).toNat = lo.toNat % 2 := by
      rw [lowBit, BitVec.toNat_setWidth_of_le (by decide), BitVec.extractLsb'_toNat,
        Nat.shiftRight_zero]
    rw [Nat.pow_succ] at bottom
    obtain ⟨eq, rem, quot⟩ := ih (lo >>> 1) (by omega)
      (by rw [shifted]; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr bottom)
    change p.2.toNat + d.toNat * p.1.toNat = _ at eq
    change p.2.toNat < _ at rem
    change p.1.toNat < _ at quot
    rw [shifted] at eq
    have bound : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
    have twice : (p.1+p.1).toNat = p.1.toNat+p.1.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have tv : t.toNat = p.2.toNat+p.2.toNat+lo.toNat%2 := by
      unfold t
      rw [BitVec.toNat_add, BitVec.toNat_add, bit,
        Nat.mod_eq_of_lt (show p.2.toNat + p.2.toNat < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    have recover := Nat.mod_add_div lo.toNat 2
    rw [divide]
    dsimp only
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    by_cases yes : t < d
    · rw [if_pos yes]
      change t.toNat + d.toNat * (p.1+p.1).toNat = _ ∧ t.toNat < _ ∧ (p.1+p.1).toNat < _
      rw [twice, Nat.mul_add]
      exact ⟨by omega, BitVec.lt_def.mp yes, by omega⟩
    · have le : d ≤ t := BitVec.le_def.mpr (not_lt.mp (mt BitVec.lt_def.mpr yes))
      have plus : (p.1+p.1+1).toNat = p.1.toNat+p.1.toNat+1 := by
        rw [BitVec.toNat_add, twice, show (1:W).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg yes]
      change (t-d).toNat + d.toNat * (p.1+p.1+1).toNat = _ ∧ (t-d).toNat < _ ∧ (p.1+p.1+1).toNat < _
      rw [plus, Nat.mul_add, Nat.mul_add, Nat.mul_one, BitVec.toNat_sub_of_le le]
      have := BitVec.le_def.mp le
      omega

def quotient (z : Wide) (d : W) := divide d (z.extractLsb' 64 64) 64 (z.setWidth 64)

theorem quotient_eq (z : Wide) (d : W) (small : d.toNat < 2^58)
    (room : z.toNat < d.toNat * 2^64) :
    let p := quotient z d
    p.1.toNat = z.toNat / d.toNat ∧ p.2.toNat = z.toNat % d.toNat := by
  have top : z.toNat / 2^64 < d.toNat := (Nat.div_lt_iff_lt_mul (by decide)).mpr room
  have high : (z.extractLsb' 64 64).toNat = z.toNat / 2^64 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (top.trans d.isLt)]
  obtain ⟨eq, rem, _⟩ := divide_spec d (z.extractLsb' 64 64) 64 (z.setWidth 64) small
    (by rwa [high]) le_rfl (z.setWidth 64).isLt
  rw [high, BitVec.toNat_setWidth, Nat.mul_comm _ (2^64), Nat.add_comm (2^64 * _),
    Nat.mod_add_div] at eq
  obtain ⟨div, mod⟩ := (Nat.div_mod_unique (by omega : 0 < d.toNat)).mpr ⟨eq, rem⟩
  exact ⟨div.symm, mod.symm⟩

variable {m n : ℕ}

def product (l r : Table) (s a : W) : Wide :=
  (lookup l a).setWidth 128 * (lookup r (s-a)).setWidth 128

theorem product_eq {w : Digits (m+n)} (hl : Fits (left w)) (hr : Fits (right w))
    (s a : W) (hs : s.toNat < 436) (ha : a ≤ s) :
    (product (build (left w)).table (build (right w)).table s a).toNat =
      splitBlock w s.toNat a.toNat := by
  have le := BitVec.le_def.mp ha
  have sub := BitVec.toNat_sub_of_le ha
  rw [product, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide), table_ok hl _ (by omega),
    table_ok hr _ (by rw [sub]; omega), sub, splitBlock, ways_eq, ways_eq]
  have fit := Nat.mul_lt_mul_of_lt_of_lt (hl.count a.toNat) (hr.count (s.toNat-a.toNat))
  exact Nat.mod_eq_of_lt fit

/-- Test sums 0 through s-1. Sum s is the implicit final bucket. -/
def choose (l r : Table) (s : W) (z : Wide) := scan (product l r s) s.toNat 0 z

theorem choose_eq {w : Digits (m+n)} (hl : Fits (left w)) (hr : Fits (right w))
    (s : W) (z : Wide) (hs : s.toNat < 436) (hz : z.toNat < (words w s.toNat).card) :
    let u := choose (build (left w)).table (build (right w)).table s z
    let p := seek (splitBlock w s.toNat) (s.toNat+1) z.toNat
    u.1.toNat = p.1 ∧ u.2.toNat = p.2 := by
  rw [by_sum] at hz
  dsimp only
  rw [← last_bucket _ _ _ hz]
  apply scan_zero _ _ _ _ s.isLt
  intro a ha
  have av : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ha.trans s.isLt)]
  rw [product_eq hl hr s _ hs (by rw [BitVec.le_def, av]; omega), av]

/-- Even when some products vanish, the selected count is a positive
divisor, and both the quotient and remainder fit in one word. -/
theorem selected {w : Digits (m+n)} (hl : Fits (left w)) (hr : Fits (right w))
    (s : W) (z : Wide) (hs : s.toNat < 436) (hz : z.toNat < (words w s.toNat).card) :
    let u := choose (build (left w)).table (build (right w)).table s z
    let v := lookup (build (right w)).table (s-u.1)
    u.1 ≤ s ∧ 0 < v.toNat ∧ v.toNat < 2^58 ∧
      u.2.toNat < (words (left w) u.1.toNat).card * v.toNat := by
  let u := choose (build (left w)).table (build (right w)).table s z
  let v := lookup (build (right w)).table (s-u.1)
  obtain ⟨a, b⟩ := choose_eq hl hr s z hs hz
  rw [by_sum] at hz
  obtain ⟨lt, sub, _⟩ := seek_spec _ _ _ hz
  rw [← a, ← b, splitBlock, ways_eq, ways_eq] at sub
  have le : u.1 ≤ s := BitVec.le_def.mpr (a.trans_le (Nat.le_of_lt_succ lt))
  have rest := BitVec.toNat_sub_of_le le
  have vv : v.toNat = (words (right w) (s.toNat-u.1.toNat)).card :=
    (table_ok hr _ (by rw [rest]; omega)).trans (by rw [rest])
  rw [← vv] at sub
  refine ⟨le, ?_, vv.trans_lt (hr.count58 _), sub⟩
  exact Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt sub)

def runSplit (w : Digits (m+n)) (s : W) (z : Wide) : Values (m+n) :=
  let l := build (left w)
  let r := build (right w)
  let u := choose l.table r.table s z
  let b := s-u.1
  let qr := quotient u.2 (lookup r.table b)
  Fin.append (l.run u.1 qr.1) (r.run b qr.2)

theorem unpack_append (v : Values m) (u : Values n) :
    unpack (Fin.append v u) = Fin.append (unpack v) (unpack u) := by
  funext i
  cases i using Fin.addCases <;> simp [unpack]

theorem split_ok {w : Digits (m+n)} (hl : Fits (left w)) (hr : Fits (right w))
    (s : W) (z : Wide) (hs : s.toNat < 436) (hz : z.toNat < (words w s.toNat).card) :
    unpack (runSplit w s z) = split w s.toNat z.toNat := by
  let l := build (left w)
  let r := build (right w)
  let u := choose l.table r.table s z
  let v := lookup r.table (s-u.1)
  let qr := quotient u.2 v
  let p := seek (splitBlock w s.toNat) (s.toNat+1) z.toNat
  obtain ⟨le, pos, small, sub⟩ := selected hl hr s z hs hz
  have rest : (s-u.1).toNat = s.toNat-u.1.toNat := BitVec.toNat_sub_of_le le
  have limit : u.1.toNat ≤ s.toNat := BitVec.le_def.mp le
  have bound : (s-u.1).toNat < 436 := by rw [rest]; omega
  have count : v.toNat = (words (right w) (s-u.1).toNat).card := table_ok hr _ bound
  have room : u.2.toNat < v.toNat * 2^64 :=
    sub.trans_le (by rw [Nat.mul_comm v.toNat]; exact Nat.mul_le_mul_right _ (hl.count _).le)
  have q : qr.1.toNat = u.2.toNat / v.toNat ∧ qr.2.toNat = u.2.toNat % v.toNat :=
    quotient_eq u.2 v small room
  have ld := half_ok hl u.1 qr.1 (by omega)
    (by rw [q.1]; exact (Nat.div_lt_iff_lt_mul pos).mpr sub)
  have rd := half_ok hr (s-u.1) qr.2 bound
    (by rw [q.2, ← count]; exact Nat.mod_lt _ pos)
  have eq : u.1.toNat = p.1 ∧ u.2.toNat = p.2 := choose_eq hl hr s z hs hz
  change unpack (Fin.append ((build (left w)).run u.1 qr.1)
    ((build (right w)).run (s-u.1) qr.2)) = _
  rw [unpack_append, ld, rd, q.1, q.2, count, rest, eq.1, eq.2, ← ways_eq]
  rfl

def runAt {k : ℕ} (e : m+n = k) (w : Digits k) (s : W) (z : Wide) : Values k := by
  subst k
  exact runSplit w s z

theorem runAt_ok {k : ℕ} (e : m+n = k) (w : Digits k) (ml : m ≤ 11) (nl : n ≤ 11)
    (width : ∀ i, w i ≤ 54) (s : W) (z : Wide) (hs : s.toNat < 436)
    (hz : z.toNat < (words w s.toNat).card) :
    unpack (runAt e w s z) = decoderAt e w s.toNat z.toNat := by
  subst k
  exact split_ok ⟨ml, fun _ => width _⟩ ⟨nl, fun _ => width _⟩ s z hs hz

def run (w : Digits n) (s : W) (z : Wide) :=
  runAt (m := (n+1)/2) (n := n/2) (by omega) w s z

theorem run_ok (w : Digits n) (len : n ≤ 22) (width : ∀ i, w i ≤ 54)
    (s : W) (z : Wide) (hs : s.toNat < 436) (hz : z.toNat < (words w s.toNat).card) :
    unpack (run w s z) = decode w s.toNat z.toNat :=
  runAt_ok (m := (n+1)/2) (n := n/2) (by omega) w (by omega) (by omega) width s z hs hz

#print axioms divide_spec
#print axioms quotient_eq
#print axioms product_eq
#print axioms selected
#print axioms split_ok
#print axioms run_ok

end Uniform2752.Rank.WordScan
