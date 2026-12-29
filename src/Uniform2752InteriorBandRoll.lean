import Uniform2752InteriorBandTarget

/-! Common suffix for the ordinary transport paths. At lag 9 the
guard has two possible origins. Each older target bit extends the
same suffix, as in EarlyRates.roll. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Target
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable (w : Target) (s : ℕ) (y : ℤ)

def bits : ℕ → ℕ
  | 0 => 0
  | h+1 => bits h + 2^h * (w.dir (s-(10+h))).toNat

def start := (y - 512 * (w.pos (s-9)).val) % 2049

def relative (n : ℕ) :=
  (y - size (n-2) * (4 * (w.pos (s-n)).val + 3 * (!(w.dir (s-n))).toNat)) % 2049

theorem bits_lt (h : ℕ) : w.bits s h < 2^h := by
  induction h with
  | zero => simp [bits]
  | succ h ih =>
    rw [bits,pow_succ]
    cases w.dir (s-(10+h)) <;> simp <;> omega

theorem truncate (h : ℕ) : w.bits s (h+1) % 2^h = w.bits s h := by
  rw [bits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (w.bits_lt s h)]

theorem older (h : ℕ) : w.bits s (h+1) < 2^h ↔ w.dir (s-(10+h)) = false := by
  rw [bits]
  have lt := w.bits_lt s h
  cases w.dir (s-(10+h)) <;> simp [lt]

theorem suffix (h : ℕ) (hs : 9+h ≤ s) :
    same ((w.pos (s-9)).val : ℤ)
      (size h * (w.pos (s-(9+h))).val + w.bits s h) := by
  induction h with
  | zero => simp [size,bits,same]
  | succ h ih =>
    let t := s-(10+h)
    have step : same (size h * (w.pos (s-(9+h))).val)
        (size h * (2*(w.pos t).val + (w.dir t).toNat)) := by
      rw [show s-(9+h) = t+1 by unfold t; omega,w.follows]
      unfold same
      rw [Int.mul_emod,Int.mul_emod (size h) (2 * (w.pos t).val + (w.dir t).toNat)]
      congr 2
      dsimp only
      omega
    have prev := ih (by omega)
    rw [show 9+(h+1) = 10+h by omega,size_succ,bits]
    push_cast
    rw [show (2 : ℤ)^h = size h by rfl]
    change same _ (2 * size h * (w.pos t).val + (w.bits s h + size h * (w.dir t).toNat))
    rw [show 2 * size h * (w.pos t).val + ((w.bits s h : ℤ) + size h * (w.dir t).toNat) =
      size h * (2 * (w.pos t).val + (w.dir t).toNat) + w.bits s h by ring]
    unfold same at *
    omega

theorem guard_pair :
    w.relative s y 9 = w.start s y ∨
    w.relative s y 9 = (w.start s y - 384) % 2049 := by
  unfold relative start
  cases w.dir (s-9) <;> norm_num [size] <;> omega

theorem roll (h : ℕ) (hs : 10+h ≤ s) :
    w.relative s y (10+h) =
      (w.start s y + 512 * w.bits s (h+1) -
        (if w.bits s (h+1) < 2^h then 3 * size (8+h) else 0)) % 2049 := by
  have e := w.suffix s (h+1) (by omega)
  rw [show 9+(h+1) = 10+h by omega] at e
  unfold relative start
  rw [show 10+h-2 = 8+h by omega]
  simp only [w.older]
  have width : size (8+h)*4 = 512 * size (h+1) := by
    rw [size_add,size_succ h,show size 8 = 256 by rfl]
    ring
  rw [mul_add,← mul_assoc (size _) 4 _,width,mul_assoc (512:ℤ)]
  unfold same at e
  cases w.dir (s-(10+h)) <;> norm_num <;> omega

#print axioms roll

#print axioms suffix
#print axioms guard_pair
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Target
