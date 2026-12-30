import Uniform2752LargeSweepGrid

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

open _root_.Short2755.Primary.RootGame.Alias29.Contacts

/-- The integer code of the n directions starting at turn t. -/
def bitWord (p : Path) (t n : ℕ) := encode n (read p t n)

theorem bitWord_succ (p : Path) (t n : ℕ) :
    bitWord p t (n+1) = 2 * bitWord p t n + (p.dir (t+n)).toNat := rfl

theorem bitWord_append (p : Path) (t n m : ℕ) :
    bitWord p t (n+m) = bitWord p t n * 2^m + bitWord p (t+n) m := by
  induction m with
  | zero => simp [show bitWord p (t+n) 0 = 0 from rfl]
  | succ m ih =>
    rw [← Nat.add_assoc,bitWord_succ,ih,bitWord_succ,pow_succ,Nat.add_assoc t n m]
    ring

theorem bitWord_suffix (p : Path) (t k i : ℕ) (hi : i ≤ k) :
    bitWord p t k % 2^i = bitWord p (t+(k-i)) i := by
  have h := bitWord_append p t (k-i) i
  rw [Nat.sub_add_cancel hi] at h
  rw [h,Nat.mul_comm (bitWord _ _ _),Nat.add_comm,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (small _ _)

theorem bitWord_high (p : Path) (t i : ℕ) :
    bitWord p t (i+1) < 2^i ↔ p.dir t = false := by
  have h := bitWord_append p t 1 i
  rw [Nat.add_comm 1 i] at h
  have first : bitWord p t 1 = (p.dir t).toNat := by
    rw [bitWord_succ]
    simp [show bitWord p t 0 = 0 from rfl]
  have lo : bitWord p (t+1) i < 2^i := small _ _
  rw [h,first]
  cases p.dir t <;> simp <;> omega

theorem aligned_target (p : Path) (t k i z dst : ℕ) (hi : i+1 ≤ k)
    (dest : dst % 2049 = ((p.site (t+k)).val * 512 + z) % 2049) :
    dst % 2049 =
      ((p.site (t+(k-(i+1)))).val * 2^(i+10) +
        (512 * (bitWord p t k % 2^(i+1)) + z)) % 2049 := by
  rw [dest,bitWord_suffix p t k _ hi]
  let a := t+(k-(i+1))
  have h : (p.site (t+k)).val =
      ((p.site a).val * 2^(i+1) + bitWord p a (i+1)) % 2049 := by
    have e : a+(i+1) = t+k := by unfold a; omega
    exact e ▸ position p a (i+1)
  rw [h,Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
  change _ = ((p.site a).val * 2^(i+10) + (512 * bitWord p a (i+1) + z)) % 2049
  rw [show i+10=i+1+9 by omega,pow_add]
  congr 1
  ring
def outerShift (p : Path) (a n : ℕ) :=
  if p.dir a = false then 3*2^(n-2) else 0

/-- The root's local relation before substituting the low bits of
the common suffix. -/
def framedSource (p : Path) (a n x : ℕ) (d : Leg) : Prop :=
  ∃ base, d.src % 2049 = (base+1024+x) % 2049 ∧
    (base*2^d.lag) % 2049 = ((p.site a).val*2^n + outerShift p a n) % 2049

theorem aligned_strip (p : Path) (t k i z x : ℕ) (d : Leg) (hi : i+1 ≤ k)
    (dest : d.dst % 2049 = ((p.site (t+k)).val * 512 + z) % 2049)
    (src : framedSource p (t+(k-(i+1))) (i+10) x d) (ne : d.delta ≠ 0) :
    onStrip (rewind (512 * (bitWord p t k % 2^(i+1)) + z)
      (if bitWord p t k % 2^(i+1) < 2^i then 3*2^(i+8) else 0)) d.lag x := by
  obtain ⟨base,hsrc,hbase⟩ := src
  have h := d.strip hsrc hbase (aligned_target p t k i z d.dst hi dest) ne
  have high : bitWord p t k % 2^(i+1) < 2^i ↔ p.dir (t+(k-(i+1))) = false := by
    rw [bitWord_suffix p t k _ hi,bitWord_high]
  rw [if_congr high rfl rfl]
  exact h

#print axioms aligned_strip
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
