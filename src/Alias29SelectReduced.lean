import Alias29Blocked
import Alias29IntegerAdjusted
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 5000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
def reduced (u : ℕ) (f : Frame g) :=
  ∏ j : f.Side, scaled u b (o.bin j.val.val) (o.tagAt j.val.val) (f.late j.val.val)
theorem reduceNum (u : ℕ) (f : Frame g) :
    numerator o u f = den u b ^ o.count.k * reduced o u f := by
  rw [numerator,←Fintype.prod_subtype_mul_prod_subtype (fun j : f.Act => (g j.val).live=true)]
  congr 1
  trans ∏ _ : f.Main, den u b
  · apply prod_congr rfl
    intro j _
    have h := j.property
    have ha : (g j.val.val).age b = 0 := by
      cases he : g j.val.val <;> simp [he,Stage.live,Stage.age] at h ⊢
    have hz : j.val.val ∉ o.z := fun t => by have := o.older _ t; omega
    simp [scaled,Overlay.bin,hz,ha]
  rw [prod_const,card_univ,f.mainCard o]
def rawPoly (u b q : ℕ) (z : Count) :=
  _root_.Alias29.Integer.poly (q-z.k-z.x-z.y-z.z) z.y z.z z.ty z.tz (num u b) (den u b)
theorem rawEq (u b q : ℕ) (z : Count) :
    selectCode u b q z place = den u b ^ z.k * rawPoly u b q z := by
  have aux (m : ℕ) : pairTerm m place (place^29) = _root_.Alias29.Integer.pair m := by
    unfold pairTerm _root_.Alias29.Integer.pair
    change _ = 1 + m*(place+place^29)
    rw [mul_add,add_assoc]
  simp only [selectCode,rawPoly,_root_.Alias29.Integer.poly,aux]
  rfl
theorem rawAt (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (i : ℕ) (hi : i < 841) :
    unpack place (selectCode u b (Fintype.card H) o.count place) i =
    den u b ^ o.count.k * unpack place (rawPoly u b (Fintype.card H) o.count) i := by
  have hd := pow_pos (rateInfo hu hb).1 o.count.k
  have eq : pack place (reduced o u) addr = rawPoly u b (Fintype.card H) o.count := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [←rawEq,←selectPacked o hu hb,pack,pack,mul_sum]
    exact sum_congr rfl fun f _ => by rw [reduceNum,mul_assoc]
  have sz : (∑ f, reduced o u f) < place := by
    refine lt_of_le_of_lt (sum_le_sum ?_) (sizeNum o hu hb hq)
    intro f _
    rw [reduceNum];exact Nat.le_mul_of_pos_left _ hd
  have bound (f : Frame g) : addr f < 841 := by
    have := f.totalCard o
    have hn := card_le_univ f.active
    unfold addr; omega
  rw [selectAt o hu hb hq _ hi,←eq,recover _ _ _ 841 bound sz i hi,atDegree,atDegree,mul_sum]
  exact sum_congr rfl fun f _ => reduceNum o u f
#print axioms rawAt
end
end Short2755.Primary.RootGame.Alias29.Reentry
