import Alias29SelectNat
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
set_option exponentiation.threshold 3000
def pairTerm (m E L : ℕ) := 1+m*E+m*L
def selectCode (u b q : ℕ) (z : Count) (R : ℕ) :=
  let d := den u b
  let p := d/2048
  let v := d/1024
  d^z.k * ((1+p*R^29)^(z.y-z.ty) * (1+v*R^29)^z.ty *
    (pairTerm p R (R^29))^(z.z-z.tz) * (pairTerm v R (R^29))^z.tz *
    (pairTerm (num u b) R (R^29))^(q-z.k-z.x-z.y-z.z))

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem selectPacked (hu : Width u) (hb : b < 11) (R : ℕ) :
    pack R (numerator o u) addr = selectCode u b (Fintype.card H) o.count R := by
  apply Nat.cast_injective (R:=ℚ)
  obtain ⟨h,_,hd,_⟩ := rateInfo hu hb
  have he := dvd_trans (by decide : 1024 ∣ 2048) hd
  have hp : (0:ℚ) < den u b := by exact_mod_cast h
  let E : ℚ := den u b * (R:ℚ)
  let L : ℚ := den u b * (R:ℚ)^29
  rw [pack,Nat.cast_sum]
  trans (den u b:ℚ)^o.count.k *
    ∑ f : Frame g, (RingHom.id ℚ) (f.selection b u o) *
      (E^Fintype.card f.Early * L^Fintype.card f.Late)
  · rw [mul_sum]
    apply sum_congr rfl
    intro f _
    rw [Nat.cast_mul,exactNum o hu hb,addr,f.totalCard o,Nat.cast_pow]
    simp only [E,L,RingHom.id_apply,pow_add,pow_mul,mul_pow]
    ring
  rw [Frame.selectionSeries]
  have e1 : (1:ℚ)/2048 * (den u b:ℚ) = ↑(den u b/2048:ℕ) := by
    rw [Nat.cast_div hd (by positivity : (2048:ℚ) ≠ 0)]
    norm_num;ring
  have e2 : (1:ℚ)/1024 * (den u b:ℚ) = ↑(den u b/1024:ℕ) := by
    rw [Nat.cast_div he (by positivity : (1024:ℚ) ≠ 0)]
    norm_num;ring
  have e3 : startRate u b * (den u b:ℚ) = num u b := by
    rw [startRate,div_mul_cancel₀ _ hp.ne']
  simp only [Frame.yFactor,Frame.zFactor,Frame.oldFactor,RingHom.id_apply,
    Bool.false_eq_true,if_false,if_true,E,L,selectCode,pairTerm,Nat.cast_add,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_one,← mul_assoc,e1,e2,e3]

theorem selectAt (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (i : ℕ) (hi : i < 841) :
    unpack place (selectCode u b (Fintype.card H) o.count place) i =
    atDegree (numerator o u) addr i := by
  rw [← selectPacked o hu hb]
  refine recover _ _ _ 841 ?_ (sizeNum o hu hb hq) i hi
  intro f
  have h := f.totalCard o
  have hn := card_le_univ f.active
  unfold addr
  omega
#print axioms selectAt
end
end Short2755.Primary.RootGame.Alias29.Reentry
