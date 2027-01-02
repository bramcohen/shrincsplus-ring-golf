import Alias29Geometry
import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false

variable {i d n : ℕ} {x y z : ℤ}


def At (d : ℕ) (x z : ℤ) :=
  2*size d*x-size d ≤ z ∧ z < 2*size d*x+size d

theorem unique {x' : ℤ} (h : At d x z) (k : At d x' z) : x = x' := by
  have scale (a b : ℤ) (lt : a < b) : 2*size d*a+size d ≤ 2*size d*b-size d := by
    have p := size_pos d
    nlinarith [mul_nonneg (show 0 ≤ size d by omega) (show 0 ≤ b-a-1 by omega)]
  rcases lt_trichotomy x x' with e|e|e
  · exact False.elim (not_le.mpr h.2 ((scale _ _ e).trans k.1))
  · exact e
  exact False.elim (not_le.mpr k.2 ((scale _ _ e).trans h.1))

theorem interval (h : At d x z) (lo : 0 < x) (hi : x < size i)
    (eq : n = i+d+2) : 0 ≤ z ∧ z < size (n-1) := by
  rw [show n-1 = i+(d+1) by omega,splitSize]
  have p := size_pos d
  constructor
  · exact le_trans (by nlinarith) h.1
  apply lt_of_lt_of_le h.2
  nlinarith [mul_nonneg (show 0 ≤ size d by omega) (show 0 ≤ size i-x-1 by omega)]

theorem quotient (_lo : 0 ≤ z) (hi : z < size (n-1)) :
    (z / 2049).toNat < 2^(n-12) := by
  have e := size_mono (show n-1 ≤ 11+(n-12) by omega)
  unfold size at hi e
  rw [pow_add] at e
  have p : 1 ≤ (2:ℤ)^(n-12) := size_pos _
  norm_num at e
  have b : ((z / 2049).toNat : ℤ) < 2^(n-12) := by omega
  exact_mod_cast b

theorem count {N : ℕ} (S : Finset (Fin N)) (eq : n = i+d+2)
    (hit : ∀ j ∈ S, 0 < (j.val : ℤ) ∧ (j.val : ℤ) < size i ∧
      reaches (1024+j.val) (d+1) y) :
    S.card ≤ 2^(n-12) := by
  choose f hf using fun j : S => lift (hit j j.property).2.2
  have bounds (j : S) := interval (d := d) (x := j.val.val) (z := f j)
    ⟨(hf j).1,(hf j).2.1⟩ (hit j j.property).1 (hit j j.property).2.1 eq
  let q (j : S) := (f j / 2049).toNat
  have inj : Function.Injective q := by
    intro j k e
    have a := (hf j).2.2
    have b := (hf k).2.2
    unfold same at a b
    have c := (bounds j).1
    have l := (bounds k).1
    unfold q at e
    have sameZ : f j = f k := by omega
    have h : At d j.val.val (f j) := ⟨(hf j).1,(hf j).2.1⟩
    rw [sameZ] at h
    have u := unique (x' := k.val.val) h ⟨(hf k).1,(hf k).2.1⟩
    exact Subtype.ext (Fin.ext (by exact_mod_cast u))
  have m (j : S) : q j ∈ range (2^(n-12)) :=
    mem_range.mpr (quotient (bounds j).1 (bounds j).2)
  simpa using card_le_card_of_injOn q (fun j _ => m j) (inj.injOn (s := ↑(univ : Finset S)))

def rho (n : ℕ) : ℚ :=
  if n = 10 then 0 else 2^(n-12) * (2^(20-n) - 1) / 511

theorem rho_nonneg (n : ℕ) : 0 ≤ rho n := by
  unfold rho
  split
  · exact le_rfl
  exact div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (by norm_num)

theorem ratio (eq : n = i+d+2) (lo : 11 ≤ n) (hi : i ≤ 8) (lag : d ≤ 9) :
    (2:ℚ)^(10-d) - 1 ≤ (2^(i+1)-1) * (2^(20-n)-1) / 511 := by
  have x : (2:ℚ)^(10-d) ≤ 2^(i+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have y : (2:ℚ)^(20-n) = 2^(10-d) * 2^(8-i) := by
    rw [← pow_add,show 10-d+(8-i) = 20-n by omega]
  have z : (2:ℚ)^(i+1) * 2^(8-i) - 1 = 511 := by
    rw [← pow_add,show i+1+(8-i) = 9 by omega]
    norm_num
  have p : (1:ℚ) ≤ 2^(8-i) := one_le_pow₀ (by norm_num)
  rw [le_div_iff₀ (by norm_num),y,← z]
  nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr p)]

theorem ten (eq : 10 = i+d+2) (lo : 0 < x) (hi : x < size i)
    (dest : 1536 ≤ y ∧ y ≤ 2048) (hit : reaches (1024+x) (d+1) y) : False := by
  obtain ⟨z,a,b,e⟩ := lift hit
  have g := interval (d := d) (z := z) ⟨a,b⟩ lo hi eq
  change 0 ≤ z ∧ z < 512 at g
  unfold same at e
  omega

end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
