import Alias29GridPack
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.CDF
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
def chunk (b z w : ℕ) :=
  (packed b >>> (6936*((z-1)+17*(w-1)))) % (2^6936)
def cnt (b x y z w : ℕ) :=
  if x*y*z*w = 0 then 0 else
  (chunk b z w >>> (24*((x-1)+17*(y-1)))) % R
def canon {α : Type} (n : ℕ) (f : ℕ → α) := match n with
  | 0 => f 0
  | n+1 => f (n+1)
theorem canon_eq {α : Type} (n : ℕ) (f : ℕ → α) : canon n f = f n := by cases n <;> rfl

theorem subword (a hi lo : ℕ) (h : lo < 289) :
    (((a >>> (6936*hi)) % 2^6936) >>> (24*lo)) % R =
      a / R^(lo+289*hi) % R := by
  let n := 6936-24*lo
  have e : 6936 = 24*lo+n := by unfold n; omega
  have d : R ∣ (2:ℕ)^n := pow_dvd_pow _ (by unfold n; omega : 24 ≤ n)
  have j : (2:ℕ)^6936 = 2^(24*lo)*2^n := by rw [← pow_add,← e]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,j,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ d,Nat.div_div_eq_div_mul,← pow_add]
  unfold R
  rw [← pow_mul,show 6936*hi+24*lo=24*(lo+289*hi) by omega]

theorem cnt_eq (b : ℕ) (m : Quad) (h : ∀ i, m i ≤ cap b+1) :
    cnt b (m 0) (m 1) (m 2) (m 3) = countAt (packed b) m := by
  have ha : cap b ≤ 8 := by unfold cap; split_ifs <;> decide
  have x := h 0; have y := h 1
  simp only [cnt,countAt,Nat.mul_eq_zero,or_assoc]
  split
  · rfl
  · unfold chunk
    rw [subword _ _ _ (by omega)]
    have e : idx (fun i => m i-1) =
        (m 0-1+17*(m 1-1)) + 289*((m 2-1)+17*(m 3-1)) := by unfold idx; ring
    rw [e]
#print axioms cnt_eq
end Short2755.Primary.RootGame.Alias29.Paths
