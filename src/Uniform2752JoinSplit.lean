import Uniform2752NetworkClash
import HonestQuerySplit

/-! Ordered answer split for the two-pass join bounds. The reply's word 2
and the low l bits are the random limb. Selection may use the entire
table outside the two producers. -/

namespace Uniform2752.JoinSplit
open Alias29.Contest Uniform2752.Clash Uniform2752.NetworkClash
noncomputable section
set_option autoImplicit false

abbrev Answer := BitVec 256
abbrev Remainder (l : ℕ) := Fin (2^64) × Fin (2^(128-l))

private def cut (n k : ℕ) (h : k ≤ n) :
    Fin (2^n) ≃ Fin (2^(n-k)) × Fin (2^k) :=
  (finCongr (show 2^n = 2^(n-k) * 2^k by rw [← pow_add, Nat.sub_add_cancel h])).trans
    finProdFinEquiv.symm

private def exchange {A B C D : Type} : ((A × B) × (C × D)) ≃ ((A × C) × (B × D)) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {l : ℕ} (h : l ≤ 128)

def parts : Answer ≃ Remainder l × Limb l :=
  let bits : Answer ≃ Fin (2^256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  ((bits.trans (cut 256 128 (by decide))).trans
    (Equiv.prodCongr (cut 128 64 (by decide)) (cut 128 l h))).trans exchange

def read (l : ℕ) (x : Answer) : Limb l :=
  ((x.extractLsb' 128 64).toFin,(x.extractLsb' 0 l).toFin)

include h in
theorem parts_read (x : Answer) : (parts h x).2 = read l x := by
  apply Prod.ext <;> apply Fin.ext
  · change x.toNat / 2^128 % 2^64 = (x.extractLsb' 128 64).toNat
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · change x.toNat % 2^128 % 2^l = (x.extractLsb' 0 l).toNat
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]

def value (l : ℕ) (x : Answer) : ℕ :=
  (x.extractLsb' 0 l).toNat + ((x.extractLsb' 128 64).toNat % 131) * 2^l

theorem limb_read (l : ℕ) (x : Answer) :
    (limb (2^64) l (read l x)).val = value l x := by
  change (x.extractLsb' 0 l).toNat + 2^l * ((x.extractLsb' 128 64).toNat % 131) = _
  rw [Nat.mul_comm (2^l)]
  rfl

variable {X I : Type} (q : I ↪ X)

abbrev Prefix (l : ℕ) := Outside q × (I → Remainder l)

def split : (X → Answer) ≃ Prefix q l × (I → Limb l) :=
  let word := ((Equiv.refl I).arrowCongr (parts h)).trans
    (Equiv.arrowProdEquivProdArrow I (fun _ => Remainder l) (fun _ => Limb l))
  ((splitQueries q).trans (Equiv.prodCongr (Equiv.refl _) word)).trans
    (Equiv.prodAssoc _ _ _).symm

theorem outside (g : X → Answer) :
    (split h q g).1.1 = fun a => g a.val := rfl

theorem at_slot (g : X → Answer) (a : I) :
    (split h q g).2 a = read l (g (q a)) :=
  parts_read h _

theorem denotes (g : X → Answer) (a : I) :
    (limb (2^64) l ((split h q g).2 a)).val = value l (g (q a)) := by
  rw [at_slot, limb_read]

open scoped Classical
variable [Fintype X] [Fintype I] [DecidableEq I] {K : Type} [Fintype K]
  (select : Outside q → K → I) (small : Fintype.card K ≤ 10988)

def group : JoinClash (X → Answer) l where
  P := Prefix q l
  fP := by
    letI : Fintype Answer := Fintype.ofEquiv _ (parts h).symm
    exact inferInstance
  γ := I
  I := K
  split := split h q
  seen p := select p.1
  small := small

theorem group_iff (g : X → Answer) :
    (group h q select small).clash g ↔
      let a := select (fun x => g x.val)
      ∃ x y, a x ≠ a y ∧ value l (g (q (a y))) = value l (g (q (a x))) := by
  let a := select (fun x => g x.val)
  change (∃ x y, a x ≠ a y ∧
    limb (2^64) l ((split h q g).2 (a y)) = limb (2^64) l ((split h q g).2 (a x))) ↔ _
  simp only [← Fin.val_inj, denotes, a]

#print axioms parts_read
#print axioms denotes
#print axioms group_iff
end
end Uniform2752.JoinSplit
