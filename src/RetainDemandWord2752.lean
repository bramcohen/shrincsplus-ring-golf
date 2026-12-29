import WarmCoverage2752

namespace RetainDemand2752
open WarmDemand2752 (Level)
open WarmSweep2752
set_option autoImplicit false
set_option maxHeartbeats 1400000

def digit (w n : Nat) := (w >>> (14*n)) % 16384

def append (w n a : Nat) := w + 16384^n*a

theorem bound {w n a : Nat} (hw : w < 16384^n) (ha : a < 16384) :
    append w n a < 16384^(n+1) := by
  unfold append
  rw [Nat.pow_succ]
  have h := Nat.mul_le_mul_left (16384^n) (show a+1 ≤ 16384 by omega)
  rw [Nat.mul_succ] at h
  omega

theorem high {w n a : Nat} (hw : w < 16384^n) (ha : a < 16384) :
    digit (append w n a) n = a := by
  rw [digit,append,Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 2^14 = (16384 : Nat) by decide,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hw,
    Nat.zero_add,Nat.mod_eq_of_lt ha]

theorem low (w n a i : Nat) (hi : i < n) :
    digit (append w n a) i = digit w i := by
  unfold digit append
  have e : 16384^n = (16384:Nat)^i * (16384 * 16384^(n-i-1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show i+(n-i-1+1) = n by omega]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.pow_mul,
    show 2^14 = (16384 : Nat) by decide, e, Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.mul_assoc,
    Nat.add_mul_mod_self_left]

theorem stable (fs : List Level) (D : Nat) (t : Test) (f : Step) (w n a i : Nat) (hi : i ≤ n) :
    sweep fs D t f (append w n a) i = sweep fs D t f w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sweep,sweep,ih (by omega)]
    have e := low w n a i hi
    unfold digit at e
    rw [e]

theorem extend (fs : List Level) (D : Nat) (t : Test) (f : Step) (w n r : Nat)
    (hw : w < 16384^n) (hd : D ≤ 31) (hp : 0 < r) (hr : r ≤ 512) :
    sweep fs D t f (append w n (r-1+512*D)) (n+1) =
      let z := sweep fs D t f w n
      (WarmMemo2752.store D (f z.1 r D) 9 (r-1) z.1, z.2 && accept fs D t z.1 r D) := by
  have e := high hw (show r-1+512*D < 16384 by omega)
  unfold digit at e
  rw [sweep,stable _ _ _ _ _ _ _ _ (Nat.le_refl _),e]
  simp only [show (r-1+512*D)%512+1 = r by omega, show (r-1+512*D)/512 = D by omega]

end RetainDemand2752
