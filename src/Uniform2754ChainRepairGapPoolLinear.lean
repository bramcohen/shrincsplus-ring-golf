import Uniform2754ChainRepairGapWholeCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u c : ℕ} {b : Fin 11}
theorem replaySum (S : Finset (Fin 63)) (V : Fin 63 → (Fin n → Status) → ℕ → ℚ)
    (a : ℕ) (i j : Bool) (g : Fin n → Status) :
    replay u b c (fun g h => ∑ l ∈ S,V l g h) a i j g =
      ∑ l ∈ S,replay u b c (V l) a i j g := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    induction a generalizing i j g with
    | zero => simp [replay,avg,compressed,innerMenu]
    | succ a ih => simp [replay,avg,linear,advanceFee,jointSum,quoteWord,ih]
  | @insert l S h ih =>
    simp only [sum_insert h]
    rw [←ih]
    clear ih
    induction a generalizing i j g with
    | zero =>
      simp only [replay,compressed,innerMenu,avg,mul_add,add_mul,sum_add_distrib,add_div]
    | succ a ih =>
      simp only [replay,linear,advanceFee,jointSum,quoteWord,ih,avg,mul_add,add_mul,sum_add_distrib,add_div]

open Cut
theorem poolPrice {k : Fin 3} (P : Fin 63 → Occurrence) (S : Finset (Fin 63))
    (V : Fin 63 → (Fin n → Status) → ℕ → ℚ)
    (hn : 0<n) (hc : c<4)
    (hp : ∀ l ∈ S,∀ a x,P l k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ l ∈ S,∀ g h,0 ≤ V l g h) (pay : ∀ l ∈ S,Paid k n b c (P l) (V l))
    (Q : ℕ → Scalar)
    (desc : WordCheck (Event.width k) b c (fun g h => ∑ l ∈ S,V l g h) Q) :
    (∑ l ∈ S,occurrenceCost (P l) k n) ≤ Load.unitCap k * starting (Event.width k) n false (Q 0) := by
  let u := Event.width k
  let R (l : Fin 63) : Quotes (Fin n) := fun a => replay u b c (V l) (b.val-a)
  refine le_trans (b := ∑ l ∈ S,Load.unitCap k * normalized u false (R l)) ?_ ?_
  · refine sum_le_sum fun l hl => compressedCost hn hc (hp l hl) (nn l hl) (pay l hl) (R l) ?_ ?_
    · intro i j g _
      simp only [R,Nat.sub_self,replay];exact le_rfl
    · intro a h i j g _
      unfold R
      rw [show b.val-a=b.val-(a+1)+1 by omega,replay,show b.val-(b.val-(a+1)+1)=a by omega]
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  let f (t : ℕ) := ((u-1:ℕ):ℚ)^(n-t) * Q 0 false false (origin t)
  have z : starting u n false (Q 0) = (∑ K : Finset (Fin n), f K.card) / (u:ℚ)^n := by
    rw [←powerset_univ,sum_powerset_apply_card]
    simp [starting,f,nsmul_eq_mul]
  simp only [normalized,numerator,Fintype.card_fin,←sum_div]
  rw [z,sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  simp only [f,R,Nat.sub_zero,←mul_sum,←replaySum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using desc.price b.val le_rfl false false (rootGroup K) (origin K.card)
    (by rw [Nat.sub_self];exact rootWindow K)
#print axioms poolPrice
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
