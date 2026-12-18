import Alias29BroadSelection
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem reducedAt (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (a c : ℕ) (ha : a<29) (hc : c<29) :
    Integer.coef (rawPoly u b (Fintype.card H) o.count) a c =
    atDegree (reduced o u) addr (a+29*c) := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (rateInfo hu hb).1 o.count.k)
  have hh : a+29*c < 841 := by omega
  rw [←readCoef,←rawAt o hu hb hq _ hh,selectAt o hu hb hq _ hh,atDegree,atDegree,mul_sum]
  exact sum_congr rfl fun f _ => reduceNum o u f
theorem exactFactor (hu : Width u) (hb : b < 11) (f : Frame g) :
    (reduced o u f:ℚ) / den u b ^ (Fintype.card f.Early + Fintype.card f.Late) =
      f.selection b u o := by
  have hd : (0:ℚ) < den u b := by exact_mod_cast (rateInfo hu hb).1
  have e := exactNum o hu hb f
  rw [reduceNum,Nat.cast_mul,Nat.cast_pow,f.totalCard o,add_assoc,pow_add] at e
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (pow_ne_zero o.count.k hd.ne')
  rw [e];ring
include o in
theorem splitAddr (hq : Fintype.card H ≤ 28) (f : Frame g) (a c : ℕ)
    (ha : a<29) (h : addr f = a+29*c) :
    Fintype.card f.Early=a ∧ Fintype.card f.Late=c := by
  have hn := card_le_univ f.active
  have e := f.totalCard o
  unfold addr at h;omega
theorem coefUpper (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (a c : ℕ) (ha : a<29) (hc : c<29) :
    (Integer.coef (rawPoly u b (Fintype.card H) o.count) a c:ℚ) / den u b ^ (a+c) ≤
      (Integer.coef (Integer.pair 1^(Fintype.card H-o.count.k)) a c:ℚ) /
        2048^(a+c) * 2^(o.count.ty + o.count.tz) := by
  rw [reducedAt o hu hb hq a c ha hc,monoAt o hq a c ha hc,atDegree,atDegree,
    Nat.cast_sum,Nat.cast_sum,sum_div,sum_div,sum_mul]
  refine sum_le_sum fun f hf => ?_
  obtain ⟨e,l⟩ := splitAddr o hq f a c ha (mem_filter.mp hf).2
  rw [←e,←l,exactFactor o hu hb,Nat.cast_one,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact monoSelection o hu f
#print axioms coefUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry
