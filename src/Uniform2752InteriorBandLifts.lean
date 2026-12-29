import Alias29Geometry
import Mathlib

/-! Interior intervals at a fixed age are disjoint on the line.
Each occupied residue lift is charged to its quotient by 2049. -/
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

#print axioms count
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
