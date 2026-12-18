import Uniform2754OutsideTripleOverlapChain
import Uniform2754OutsideTripleOverlapUnits
import Uniform2754OutsideTripleRepairPivot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 26000

theorem monoBill {h : ℕ} (hh : h ≤ 8) : Monotone (bill h) := by
  apply monotone_nat_of_le_succ
  intro m
  by_cases ok : m < 21
  · exact mono ⟨h,by omega⟩ ⟨m,ok⟩
  simp [bill,ok,show ¬m+1<21 by omega]

theorem nextBill {h : ℕ} (hh : h < 8) (m : ℕ) :
    1795 * bill h (m+1) + 192 * bill h (m+2) + 32 * bill h (m+4) +
    16 * bill h (m+6) + 12 * bill h (m+12) ≤ 2047 * bill (h+1) m := by
  by_cases ok : m < 21
  · exact advance ⟨h,hh⟩ ⟨m,ok⟩
  simp only [bill, if_neg (show ¬m+1<21 by omega),if_neg (show ¬m+2<21 by omega),
    if_neg (show ¬m+4<21 by omega),if_neg (show ¬m+6<21 by omega),
    if_neg (show ¬m+12<21 by omega),if_neg ok]
  omega

def delta (h m c : ℕ) : ℚ := (bill h (m+units c):ℚ) - bill h (m+1)

theorem weights {h : ℕ} (hh : h < 8) (m : ℕ) :
    (bill h (m+1):ℚ) + (∑ c ∈ range 6, delta h m c * (2^(2+c)/2047)) ≤
      bill (h+1) m := by
  have z : 1795 * (bill h (m+1):ℚ) + 192 * bill h (m+2) + 32 * bill h (m+4) +
      16 * bill h (m+6) + 12 * bill h (m+12) ≤ 2047 * bill (h+1) m := by
    exact_mod_cast nextBill hh m
  norm_num [sum_range_succ,delta,units]
  linarith only [z]

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
    {B F : Finset (Fin n)}

def short (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (F : Finset (Fin n)) :=
  ∀ i ∈ F, ∀ a c, c < 6 →
    (∑ x, if depth k t r x = c then W (update a i x) else 0) ≤
      2^(2+c)/2047 * ∑ x, W (update a i x)

theorem remove (nn : ∀ a,0 ≤ W a) (R : short k t r W F) {i : Fin n}
    (hi : i ∈ F) (a : Bucket n) {h : ℕ} (hh : h < 8) (m : ℕ) :
    (∑ x, (bill h (m+units (depth k t r x)):ℚ) * W (update a i x)) ≤
      (bill (h+1) m:ℚ) * ∑ x, W (update a i x) := by
  let g := fun x => W (update a i x)
  have eq (x : Ticket) :
      (bill h (m+units (depth k t r x)):ℚ) * g x =
      (bill h (m+1):ℚ) * g x +
        ∑ c ∈ range 6, delta h m c * (if depth k t r x = c then g x else 0) := by
    let d := depth k t r x
    by_cases early : d < 6
    · rw [sum_eq_single_of_mem d (mem_range.mpr early), if_pos (show depth k t r x=d from rfl)]
      · unfold delta d; ring
      intro b _ ne
      rw [if_neg (show depth k t r x ≠ b from Ne.symm ne),mul_zero]
    have late : units (depth k t r x)=1 := by change units d=1; unfold units; split_ifs <;> omega
    rw [late,sum_eq_zero,add_zero]
    intro c hc
    have v := mem_range.mp hc
    rw [if_neg (show depth k t r x ≠ c from show d ≠ c by omega),mul_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weights hh m) (sum_nonneg
    (fun x _ => nn (update a i x))))
  change (∑ x, (bill h (m+units (depth k t r x)):ℚ)*g x) ≤ _
  simp_rw [eq]
  rw [sum_add_distrib,←mul_sum,add_mul,sum_mul]
  refine add_le_add le_rfl ?_
  rw [sum_comm]
  apply sum_le_sum
  intro c hc
  rw [←mul_sum,mul_assoc]
  have pos : 0 ≤ delta h m c := by
    unfold delta
    apply sub_nonneg.mpr
    exact Nat.cast_le.mpr (monoBill hh.le (by unfold units;split_ifs <;> omega))
  exact mul_le_mul_of_nonneg_left (R i hi a c (mem_range.mp hc)) pos

theorem average (reserve : ℕ) (nn : ∀ a,0 ≤ W a) (R : short k t r W F) (sub : B ⊆ F)
    (h : ℕ) (limit : h+B.card ≤ 8) :
    (∑ a, (bill h (reserve+load k t r a B):ℚ)*W a) ≤ (bill (h+B.card) reserve:ℚ) * ∑ a,W a := by
  induction B using Finset.induction_on generalizing h with
  | empty => simp [load,mul_sum]
  | @insert i B hi ih =>
    rw [card_insert_of_notMem hi,show h+(B.card+1)=h+1+B.card by omega] at limit ⊢
    have mem := sub (mem_insert_self i B)
    have b := ih ((subset_insert i B).trans sub) (h+1) limit
    refine le_trans ?_ b
    let u := fun a : Bucket n => (bill h (reserve+load k t r a (insert i B)):ℚ)*W a
    let v := fun a : Bucket n => (bill (h+1) (reserve+load k t r a B):ℚ)*W a
    change (∑ a,u a) ≤ ∑ a,v a
    rw [←one_mul (∑ a,v a)]
    apply pivot_bound u v i 1
    intro a
    have stable (x : Ticket) : load k t r (update a i x) B = load k t r a B := by
      apply sum_congr rfl
      intro j hj
      rw [update_of_ne (show j ≠ i from fun z => hi (z ▸ hj))]
    have add (x : Ticket) : load k t r (update a i x) (insert i B) =
        load k t r a B + units (depth k t r x) := by
      rw [←stable x]
      unfold load
      rw [sum_insert hi,update_self,add_comm]
    simp only [u,v,add,stable,one_mul,←mul_sum,←Nat.add_assoc]
    exact remove nn R mem a (by omega) (reserve+load k t r a B)

#print axioms average
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Units
