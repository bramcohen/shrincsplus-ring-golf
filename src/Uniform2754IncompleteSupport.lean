import Uniform2754IncompleteInjections
import Alias29PinDistance
import Alias29ContactsInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2000000

theorem supportAge (a w : Path) {u i j : ℕ} {x : ℤ} (rev : Bool)
    (ha : (a.site 0).val < u) (hw : (w.site 0).val < u)
    (m : FrameOf.marker ⟨Sibling w i,rev⟩ (unitTape a) (i+1) j x ()) :
    1024 < u*2^(i+1+j) := by
  have hs : (Sibling w i).val < u*2^(i+1) := by
    have h := pathWidth w hw i
    have b : (!(w.dir i)).toNat ≤ 1 := by cases w.dir i <;> decide
    rw [pow_succ,← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mod_le (2*(w.site i).val+(!(w.dir i)).toNat) 2049) (by omega)
  have ht := pathWidth a ha (i+1)
  have h1 : ((Sibling w i).val:ℤ) < u*size (i+1) := by unfold size; exact_mod_cast hs
  have h2 : ((a.site (i+1)).val:ℤ) < u*size (i+1) := by unfold size; exact_mod_cast ht
  let z := orient rev (Sibling w i).val (a.site (i+1)).val 0
  have h3 : -((u:ℤ)*size (i+1)) < z ∧ z < u*size (i+1) := by
    unfold z orient
    rw [show size 0=1 by rfl]
    split <;> omega
  have e := orientReach rev (Sibling w i).val 0 (tapeReach a.site a.dir a.follows (i+1) j)
  rw [Nat.zero_add] at e
  by_contra! bad
  have age : (↑u:ℤ)*size (i+1+j) ≤ 1024 := by unfold size; exact_mod_cast bad
  refine Partial.excludeMark (r:=(u:ℤ)-1) (n:=i+1) (z:=z) ?_ ?_ e
    ⟨x,m.1,m.2.1,m.2.2.symm⟩ ?_
  · rw [sub_add_cancel,neg_mul]; exact h3.1
  · rw [sub_add_cancel]; exact h3.2
  rw [sub_add_cancel]; exact age

theorem actualSupport {k : Fin 3} {n i : ℕ} {x : Ticket} {b : Bucket n}
    {zs : Trail n} (h : actual k i x b zs) (m : Cover.Mark (Fin n)) (hm : m ∈ zs) :
    2048 ≤ Event.width k * 2^(i+1+m.i) := by
  have a := supportAge (Event.path k (b m.key)) (Event.path k x) (i:=i) (j:=m.i)
    (x:=m.x) (!(Event.path k x).dir i) (Event.owner k (b m.key)).isLt
    (Event.owner k x).isLt (listed h m hm).2
  have eq : Event.width k * 2^(i+1+m.i) = 2^(4+k.val+(i+1+m.i)) := by
    rw [Event.width, pow_add 2 (4+k.val),pow_add 2 4]; rfl
  rw [eq] at a ⊢
  change 2^11 ≤ 2^(4+k.val+(i+1+m.i))
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  by_contra! small
  exact (not_le.mpr a) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4+k.val+(i+1+m.i) ≤ 10 by omega))

def initScale (u t : ℕ) : ℚ :=
  max 1 (if 1024 < u*2^t then
    2048 * (↑(ceiling (u*2^t)-2^t/2049):ℚ) / (2^t * ↑(u-1)) else 0)

theorem firstPosition {u t x : ℕ} (hx : x < u) (r : Site) (age : 1024 < u*2^t) :
    ((firstFiber u t x r.val).card:ℚ) / (2^t * ↑(u-1)) ≤ initScale u t / 2048 := by
  rw [initScale,if_pos age,le_div_iff₀ (by norm_num : (0:ℚ)<2048)]
  refine le_trans ?_ (le_max_right _ _)
  rw [mul_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (firstCap hx r.isLt)) (by norm_num)) (by positivity)

#print axioms actualSupport
#print axioms firstPosition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
