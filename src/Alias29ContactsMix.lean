import Alias29ContactsQuote
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset RateAudit Contacts Contacts.Masks
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

def iid (n : ℕ) (p : ℚ) :=
  ∑ i : Column, uniform i * ∑ m : Mask, Masks.sign m * price (oneKey i m) p p ^ n
def mixPrice (n : ℕ) : ℚ := iid n (1/7)

theorem iidEq {H : Type} [Fintype H] (p : ℚ) (x : Site) :
    singlePrice x (fun _ : H => p) (fun _ => p) = iid (Fintype.card H) p := by
  unfold singlePrice iid
  simp_rw [onePrice,prod_const,card_univ]

theorem unitColumn : ∑ i,uniform i = 1 := by
  unfold uniform
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul]
  norm_num

theorem fractionLe {H : Type} (x : Site) (t : Sample H) : fraction x t ≤ 1 := by
  refine le_trans ?_ unitColumn.le
  unfold fraction Masks.pass
  refine sum_le_sum fun i _ => ?_
  unfold Masks.ind uniform
  split <;> norm_num

theorem flatBounds (x : Site) : Bounds x (fill x (1/7) (1/7)) (1/7) (1/7) := by
  refine ⟨?_,fillSum ..,(fillCenter ..).le,?_,by norm_num⟩
  · intro s; unfold fill;split_ifs <;> norm_num
  · intro s h
    have ne : s≠x := by rintro rfl;exact (regionEnd _).1 h
    simp [fill,h,ne];split <;> norm_num

theorem mixRange (n : ℕ) : 0 ≤ mixPrice n ∧ mixPrice n ≤ 1 := by
  let a := fun _ : Fin n => (1/7:ℚ)
  let w := fun _ : Fin n => fill 0 (1/7) (1/7)
  have b : ∀ i, Bounds 0 (w i) (a i) (a i) := fun _ => flatBounds 0
  have e := suffixMoment b 1
  rw [firstFlat 0 _ a (fun _ => fillFlat ..)] at e
  simp only [w,fillCenter,a,iidEq,Fintype.card_fin,pow_one] at e
  rw [mixPrice,←e]
  let μ := suffixLaw b
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (μ.pos i) (fractionPos _ _)
  · refine le_trans ?_ μ.unit.le
    unfold Law.ev
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (μ.pos i) (fractionLe _ _)

theorem expandSite (q : ℕ) (k : HitKey) (p : ℚ) :
    price k p p ^ q =
      ∑ n ∈ range (q + 1), (7*p)^n * (1-7*p)^(q-n) *
        (Nat.choose q n : ℚ) * price k (1/7) (1/7)^n := by
  have e : price k p p = (7*p * price k (1/7) (1/7)) + (1-7*p) := by
    unfold price;ring
  rw [e,add_pow]
  apply sum_congr rfl
  intro n _
  rw [mul_pow];ring

theorem mixBinomial {H : Type} [Fintype H] (p : ℚ) :
    packedOne (fun _ : H => p) (fun _ => p) =
    ∑ n ∈ range (Fintype.card H + 1), (7*p)^n * (1-7*p)^(Fintype.card H-n) *
      (Nat.choose (Fintype.card H) n : ℚ) * mixPrice n := by
  rw [←onePack 0,iidEq]
  unfold mixPrice iid
  simp_rw [expandSite (Fintype.card H) _ p,mul_sum]
  rw [sum_comm (s:=range _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=range _)]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  ring

#print axioms mixRange
#print axioms mixBinomial
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
