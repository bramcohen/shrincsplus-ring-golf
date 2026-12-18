import Alias29ContactsBits
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def num (u b : ℕ) := if b=0 then 0 else if b ≤ 2 then u else
  if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1
def den (u b : ℕ) := if b ≤ 2 then 4096*(u-1) else
  if b=3 then 8192*(u-1) else if b=4 then 131072*(u-1) else 4096
def startRate (u b : ℕ) : ℚ := (num u b:ℚ)/den u b
def starts (u b : ℕ) := if b=0 then 4 else if b=1 then
  (if u=16 then 3 else if u=32 then 2 else 1) else 0

def startTest (u : ℕ) (b : Fin 11) :=
  decide (0 < den u b.val ∧
    (3 ≤ b.val → den u b.val ≤ num u b.val * 4096) ∧
    ∀ i : Fin 4, 1024 < u * 2^(4*b.val+i.val) →
      starts u b.val ≤ i.val ∧
      ((ceiling (u * 2^(4*b.val+i.val)) - 2^(4*b.val+i.val)/2049) *
      den u b.val ≤ num u b.val * (2*(u-1)*2^(4*b.val+i.val))))

def guardTest (u : ℕ) := (ceiling (u*2^44)-2^44/2049)*2048 ≤ (u-1)*2^44

def Width (u : ℕ) := u=16 ∨ u=32 ∨ u=64

theorem startCertified {u : ℕ} (hu : Width u) (b : Fin 11) : startTest u b = true := by
  revert b
  rcases hu with rfl|rfl|rfl <;> decide +kernel

theorem guardCertified {u : ℕ} (hu : Width u) : guardTest u := by
  unfold guardTest
  rcases hu with rfl|rfl|rfl <;> decide +kernel

theorem initialGuard {u x r : ℕ} (hu : Width u) (hx : x < u) (hr : r < 2049) :
    (firstFiber u 44 x r).card * 2048 ≤ (u-1)*2^44 :=
  (Nat.mul_le_mul_right 2048 (firstCap hx hr)).trans (guardCertified hu)

theorem pathWidth (w : Path) {u : ℕ} (hw : (w.site 0).val < u) (n : ℕ) :
    (w.site n).val < u*2^n := by
  have e := position w 0 n
  rw [zero_add] at e
  rewrite [e]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (flatten_lt hw _)

theorem reachable {H : Type} (p : Tapes H) (w : Path) {t : ℕ} {h : H} {u : ℕ}
    (hp : (p.pos h 0).val < u) (hw : (w.site 0).val < u) (a : Used p w t h) :
    1024 < u*2^t := by
  have x := pathWidth ⟨p.pos h,p.dir h,p.follows h⟩ hp t
  change (p.pos h t).val < u*2^t at x
  have y := pathWidth w hw t
  by_contra! n
  exact aliasSeparated (usedAlias p w a) (z:=((p.pos h t).val : ℤ)-(w.site t).val)
    rfl (by omega) (by omega)

theorem priceOrigin {H : Type} (p : Tapes H) (w : Path) {b : Fin 11} {j : Fin 4}
    {h : H} {u : ℕ} (hu : Width u) (hp : (p.pos h 0).val < u) (hw : (w.site 0).val < u)
    (a : Used p w (4*b.val+j.val) h) (r : Site) :
    starts u b.val ≤ j.val ∧
    ((firstFiber u (4*b.val+j.val) (w.site 0).val r.val).card : ℚ) ≤
      startRate u b.val * (2*(u-1)*2^(4*b.val+j.val) : ℕ) := by
  have d := of_decide_eq_true (startCertified hu b)
  obtain ⟨i,jj⟩ := d.2.2 j (reachable p w hp hw a)
  refine ⟨i,?_⟩
  have c := (Nat.mul_le_mul_right _ (firstCap hw r.isLt)).trans jj
  unfold startRate
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr d.1)).mpr
  exact_mod_cast c

#print axioms priceOrigin
#print axioms initialGuard
end Short2755.Primary.RootGame.Alias29.Reentry
