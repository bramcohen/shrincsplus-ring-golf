import Uniform2754OutsideTripleOwnerSingle
import Uniform2754OutsideTripleInteriorMark
import Uniform2754OutsideTripleOwnerWide
import Uniform2754OutsideTripleOwnerPins
import Uniform2754OutsideTripleInteriorCascade
import Uniform2754OutsideTripleOverlapPeel
import Uniform2754OutsideTripleOwnerMulti
import Uniform2754OutsideTripleOwnerWeight
import Uniform2754OutsideTripleInteriorMix
import Uniform2754OutsideTripleOverlapCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
noncomputable section
open Finset Contacts Batch Tensor Function Window Window.Owner
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {n t b : ℕ} {k : Fin 3} {r : Ticket} {L : List (Mark n)}

theorem stableMarks (ok : ∀ m ∈ L, valid m ∧ t < m.u) (hb : b≤1) (ht : t≤26)
    (a : Bucket n) (i : Fin n)
    (sep : ∀ m ∈ L, m.i = i → t+8+b < m.u+m.c)
    (x y : Ticket) (h : fixed k (t+10+b) x y) :
    cost k r L (update a i x) = cost k r L (update a i y) := by
  have eq : tag k x = tag k y :=
    Prod.ext (later h 44 (by omega) le_rfl) (congrArg (fun z => z.2.1) h.1)
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext l
    by_cases e : l=i
    · subst l; simp only [comp_apply,update_self,eq]
    simp only [comp_apply,update_of_ne e]
  unfold cost
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr_right fun hm => ?_)
  by_cases e : m.i = i
  · obtain ⟨⟨c,_,u⟩,_⟩ := ok m hm
    have s := sep m hm e
    have pos := later h (m.u+1+m.c) (by omega) (by omega)
    simp only [e,update_self,At,pos]
  simp only [update_of_ne e]

theorem markLocal (ok : ∀ m ∈ L, valid m ∧ t < m.u) (hb : b≤1) (ht : t≤26)
    (i : Fin n) : Repair.Local k t r (cost k r L) i (0,b) (1/(511+512*(b:ℚ))) := by
  intro a
  have nn (x : Ticket) : 0 ≤ cost k r L (update a i x) := indNN _
  by_cases can : ∃ x, At k t r (0,b) x ∧ cost k r L (update a i x) ≠ 0
  · obtain ⟨x,hx,h⟩ := can
    have z : holds k r L (update a i x) := by
      by_contra no
      simp [cost,Masks.ind,no] at h
    have sep (m) (hm : m ∈ L) (e : m.i = i) : t+8+b < m.u+m.c := by
      obtain ⟨⟨c,y,_⟩,after⟩ := ok m hm
      have w := z m hm
      rw [e,update_self] at w
      exact lt_of_not_ge fun bad => pairNo after bad c hb y hx w
    have pos : 0 < Event.width k*2^(t+10+b)/2049 := by
      have lo : 16 ≤ Event.width k := by fin_cases k <;> decide +kernel
      have u := Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide : 0<2) (show 10 ≤ t+10+b by omega))
      exact lt_of_lt_of_le (by decide : 0 < 16*2^10/2049) (Nat.div_le_div_right u)
    refine (Window.Owner.charge (At k t r (0,b)) (fixed k (t+10+b)) _ nn
      (stableMarks ok hb ht a i sep) pos (count k (by omega)) (upperSingle hb k r)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => nn x)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr pos) (by positivity),one_mul]
    exact_mod_cast arith k ⟨t,by omega⟩ ⟨b,by omega⟩ hx.2.1
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg (by positivity) (sum_nonneg fun x _ => nn x))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun h => can ⟨x,hx,h⟩ : cost k r L (update a i x) = 0).le
  exact le_rfl
end
noncomputable section
open Finset Contacts Batch Tensor Paths Window Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000
variable {n j : ℕ} {k : Fin 3} {r : Ticket}

def selected (j : ℕ) (k : Fin 3) (v : Names n) (T : List ℕ) (a : Bucket n) (r : Ticket) :=
  pins j k a r v ∧ ∀ t∈T,repair t k n a r

theorem selectedMean (T : List ℕ) (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) (v : Names n) (r : Ticket) :
    (avg fun a => Masks.ind (selected j k v T a r)) ≤
      (1/512)^T.length * avg (booked k j r v) := by
  have ok (m) (hm : m ∈ three j v) : m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T,t < m.u := by
    obtain ⟨h,e⟩ := admissible v hj m hm
    rw [e]
    exact ⟨h.2.1,by have := h.1; omega,pre⟩
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ ((wide (k:=k) (r:=r) T sorted pre hj hn (three j v) ok).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => belowBooked v a) (by positivity)))
  unfold mass
  apply sum_le_sum
  intro a _
  unfold Masks.ind
  split
  · rename_i e
    rw [if_pos (And.intro e.1.1.1 e.2),fromPins hj e.1]
  split
  · exact indNN _
  exact le_rfl

theorem selectedCost (T : List ℕ) (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) (v : Names n) (k : Fin 3) :
    (avg fun a => Load.unitCap k * avg (fun r => Masks.ind (selected j k v T a r))) ≤
      Load.unitCap k * (Returns.coarse j k v.1 * (1/512)^T.length) *
      (2050/2048)^3 * guardOnly n := by
  have b (r : Ticket) : (avg fun a => Masks.ind (selected j k v T a r)) ≤
      ((1/512)^T.length * guardFactor k j v.1) * avg (fun a => Masks.ind (guardEvent k n a r)) := by
    rw [mul_assoc]
    exact (selectedMean T sorted pre hj hn v r).trans (mul_le_mul_of_nonneg_left
      (bookedBound k j r v hj) (by positivity))
  have h : (avg fun a => Load.unitCap k * avg (fun r => Masks.ind (selected j k v T a r))) ≤
      ((1/512)^T.length * guardFactor k j v.1) * occurrenceCost guardEvent k n := by
    rw [occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
      (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),
      mul_left_comm ((1/512)^T.length * guardFactor k j v.1),Paired.swapAvg,Paired.swapAvg
        (fun a r => Masks.ind (guardEvent k n a r)),←avgTimes ((1/512)^T.length * guardFactor k j v.1)]
    exact mul_le_mul_of_nonneg_left (avgMono b) (Load.capPos _)
  have nn : 0 ≤ ((1/512)^T.length * guardFactor k j v.1) := by
    unfold guardFactor Returns.coarse marginal
    positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (pureGuard k n) nn).trans_eq ?_)
  unfold guardFactor
  ring
end
noncomputable section
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000

structure Sheet (n j : ℕ) where
  D : Traffic n
  T : List ℕ
  sorted : T.Pairwise (· > ·)
  pre : ∀ t∈T,t<j
  complete : ∀ t<j, t∈T ∨ ∃ i,t∈D.times i

variable {n j : ℕ} {k : Fin 3} {r : Ticket}

def covers (k : Fin 3) (r : Ticket) (C : Finset (Sheet n j)) :=
  ∀ a, deepAt j k n a r → ∃ s ∈ C, s.D.along k r a ∧ ∀ t∈s.T, repair t k n a r

theorem finiteBook (k : Fin 3) (r : Ticket) (hj : j≤27) :
    ∃ C : Finset (Sheet n j), covers k r C := by
  let X := {a : Bucket n // deepAt j k n a r}
  have one (x : X) : ∃ s : Sheet n j,s.D.along k r x.val ∧ ∀ t∈s.T,repair t k n x.val r := by
    obtain ⟨D,T,h,u,v,w,l,d⟩ := Traffic.cover hj x.property
    exact ⟨⟨D,T,h,u,w⟩,⟨l,d⟩,v⟩
  choose f ok using one
  refine ⟨univ.image f,?_⟩
  intro a ha
  exact ⟨f ⟨a,ha⟩,mem_image_of_mem f (mem_univ _),ok ⟨a,ha⟩⟩

theorem collectSheets {C : Finset (Sheet n j)} (ok : covers k r C)
    (P : Bucket n → Prop) (h : ∀ a, P a → deepAt j k n a r) :
    (∑ a, Masks.ind (P a)) ≤ ∑ s ∈ C,
      mass (s.D.weight k r) (fun a => P a ∧ ∀ t∈s.T, repair t k n a r) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  have nn (s : Sheet n j) (_ : s ∈ C) : 0 ≤ @ite ℚ (P a ∧ ∀ t∈s.T,repair t k n a r)
      (Classical.propDecidable _) (s.D.weight k r a) 0 := by split; exact indNN _; exact le_rfl
  by_cases p : P a
  · obtain ⟨s,hs,u,v⟩ := ok a (h a p)
    refine le_trans ?_ (single_le_sum nn hs)
    rw [if_pos ⟨p,v⟩,Traffic.weight,Masks.ind,Masks.ind,if_pos p,if_pos u]
  rw [Masks.ind,if_neg p]
  exact sum_nonneg nn

namespace Sheet
variable (s : Sheet n j)

def orderPrice (k : Fin 3) (r : Ticket) (v : Names n) :=
  s.D.factor s.T * ∑ a,s.D.weight k r a * booked k j r v a

theorem order (hj : j≤27) (hn : n≤28) (v : Names n) :
    mass (s.D.weight k r) (fun a => pins j k a r v ∧ ∀ t∈s.T,repair t k n a r) ≤
      s.orderPrice k r v := by
  have ok (m) (hm : m ∈ three j v) : m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈s.T,t < m.u := by
    obtain ⟨h,e⟩ := admissible v hj m hm
    rw [e]
    exact ⟨h.2.1,by have := h.1;omega,s.pre⟩
  have b := s.D.bound (s.D.supported k r) s.T s.sorted s.pre hj hn (three j v) ok
  refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (belowBooked v a)
      (s.D.supported k r |>.nn a)) (s.D.factorNN _)))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i e
    rw [if_pos (And.intro e.1.1.1 e.2),weightedCost,fromPins hj e.1,mul_one]
  split
  · exact mul_nonneg (s.D.supported k r |>.nn a) (indNN _)
  exact le_rfl

structure Quote (k : Fin 3) (r : Ticket) where
  rate : ℕ → Token → ℚ
  budget : InteriorBudget k j r (fun a => s.D.weight k r a * taken k r a) rate
  table : InteriorTable n rate

def Quote.price {s : Sheet n j} (Q : s.Quote k r) :=
  s.D.factor s.T * (Q.table.price 0 0 0 * Q.budget.C [])

theorem residual (hj : j≤27) (hn : n≤28) (Q : s.Quote k r) :
    mass (s.D.weight k r) (fun a => rest j k n a r ∧ ∀ t∈s.T,repair t k n a r) ≤ Q.price :=
  mixBillAt _ (s.D.factorNN s.T) _ (s.D.supported k r).nn Q.budget Q.table
    (s.D.bound (s.D.supported k r) s.T s.sorted s.pre hj hn) s.pre hj hn

end Sheet

theorem orders {C : Finset (Sheet n j)} (ok : covers k r C)
    (hj : j≤27) (hn : n≤28) (v : Names n) :
    (∑ a,Masks.ind (pins j k a r v)) ≤ ∑ s∈C,s.orderPrice k r v :=
  (collectSheets ok _ (fun _ e => e.1.1)).trans (sum_le_sum fun s _ => s.order hj hn v)

theorem residuals {C : Finset (Sheet n j)} (ok : covers k r C)
    (hj : j≤27) (hn : n≤28) (Q : ∀ s ∈ C, s.Quote k r) :
    (∑ a,Masks.ind (rest j k n a r)) ≤ ∑ s∈C.attach,(Q s.val s.property).price := by
  refine (collectSheets ok _ (fun _ e => e.1)).trans ?_
  rw [← sum_attach]
  exact sum_le_sum fun s _ => s.val.residual hj hn (Q s.val s.property)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
