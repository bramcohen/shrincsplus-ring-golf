import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Defs
set_option autoImplicit false

/-! Finite core of checklist 2.2.5, R1Owner: "define I on the offered packets and prove coarse
injectivity on truncated labels". Abstract: packets `P`, raw words `R`, truncated labels `L`,
a finite set `offers` of offered packets, a table `P → R` and a map `trunc : R → L`
(`truncate (label _)`). -/

namespace Uniform2754.R1Owner

variable {P R L D : Type}

/-- "For each successful place compute the finite map I[packet of offered pair] =
truncate(label(table[packet]))." -/
def I (trunc : R → L) (table : P → R) (p : P) : L := trunc (table p)

/-- "Duplicate packets give the same entry." -/
theorem I_dup (trunc : R → L) (table : P → R) {p q : P} (h : p = q) :
    I trunc table p = I trunc table q := by
  subst h
  rfl

/-- "This map is constant under the two changes of table required by the local proof"
(replacement of vacant cells / replay): tables agreeing on the offered packets give the same
`I` on them. -/
theorem I_congr (trunc : R → L) (offers : Finset P) {t t' : P → R}
    (h : ∀ p ∈ offers, t p = t' p) {p : P} (hp : p ∈ offers) :
    I trunc t p = I trunc t' p := by
  unfold I
  rw [h p hp]

/-- "Thus I agrees even when selected labels vary": the two whole maps agree on the offers. -/
theorem I_eqOn (trunc : R → L) (offers : Finset P) {t t' : P → R}
    (h : ∀ p ∈ offers, t p = t' p) :
    ∀ p ∈ offers, I trunc t p = I trunc t' p :=
  fun _ hp => I_congr trunc offers h hp

/-- "Coarse is injective on truncated labels by remainder and quotient at 2^120": for a low
component below `B` the pair is recovered from `lo + B * hi`. -/
theorem coarse_inj {B lo hi lo' hi' : ℕ} (hB : 0 < B) (hlo : lo < B) (hlo' : lo' < B)
    (h : lo + B * hi = lo' + B * hi') : lo = lo' ∧ hi = hi' := by
  have hmod : (lo + B * hi) % B = (lo' + B * hi') % B := by rw [h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hlo'] at hmod
  subst hmod
  refine ⟨rfl, ?_⟩
  have h2 : B * hi = B * hi' := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left hB h2

/-- "Coarse injectivity": two offered packets with equal index data `idx` and equal truncated
label are equal. -/
def CoarseInj (idx : P → D) (trunc : R → L) (offers : Finset P) (t : P → R) : Prop :=
  ∀ p ∈ offers, ∀ q ∈ offers, idx p = idx q → I trunc t p = I trunc t q → p = q

/-- Coarse injectivity transfers between tables that agree on the offered packets
(invariance of `I` under replacement of vacancies / replay). -/
theorem CoarseInj.transfer {idx : P → D} {trunc : R → L} {offers : Finset P} {t t' : P → R}
    (h : ∀ p ∈ offers, t p = t' p) (hc : CoarseInj idx trunc offers t) :
    CoarseInj idx trunc offers t' := by
  intro p hp q hq hi hl
  apply hc p hp q hq hi
  rw [I_congr trunc offers h hp, I_congr trunc offers h hq]
  exact hl

end Uniform2754.R1Owner
