import Uniform2754ChainRepairGapWholeTable
import Alias29ContactsPairCertificate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u c : ℕ} {b : Fin 11} {V : (Fin n → Status) → ℕ → ℚ}

def replay (u : ℕ) (b : Fin 11) (c : ℕ) (V : (Fin n → Status) → ℕ → ℚ) :
    ℕ → Local (Fin n)
  | 0 => fun i _ g => avg (fun f => compressed b c u (stencil b.val f) V i g)
  | a+1 => fun i j g => avg (fun f => linear u (b.val-(a+1)) f mark4 (replay u b c V a) i j g)

structure WordCheck (u : ℕ) (b : Fin 11) (c : ℕ) (V : (Fin n → Status) → ℕ → ℚ)
    (Q : ℕ → Scalar) : Prop where
  last : ∀ i j g w, Describes b.val g w →
    avg (fun f => compressed b c u (stencil b.val f) V i g) ≤ Q b.val i j w
  next : ∀ a,a<b.val → ∀ i j (g : Fin n → Status) w, Describes a g w →
    (∑ p,weight g u a p * avg (fun x => wholeRow u a n w i j (Q (a+1)) x (load p))) ≤ Q a i j w

theorem WordCheck.price {Q : ℕ → Scalar} (desc : WordCheck u b c V Q)
    (a : ℕ) (l : a ≤ b.val) (i j : Bool) (g : Fin n → Status) (w : Window)
    (d : Describes (b.val-a) g w) :
    replay u b c V a i j g ≤ Q (b.val-a) i j w := by
  induction a generalizing i j g w with
  | zero => exact desc.last i j g w d
  | succ a ih =>
    rw [replay]
    refine le_trans ?_ (desc.next _ (by omega) i j g w d)
    have e := wholeStep (u:=u) i j d (L:=replay u b c V a) (F:=Q (b.val-(a+1)+1))
    rw [Fintype.card_fin] at e
    refine e ?_
    rw [show b.val-(a+1)+1=b.val-a by omega]
    exact ih (by omega)

theorem rootWindow (K : Finset (Fin n)) : Describes 0 (rootGroup K) (origin K.card) := by
  have r := rootFits K
  have e (a : ℕ) (l : 0<a) (u : a<4) : atAge 0 (rootGroup K) a=∅ := by
    ext j;by_cases h : j∈K <;> simp [atAge,rootGroup,h,ageAt] <;> omega
  refine ⟨initial _,r.k,?_,?_,?_,r.tx,r.ty,r.tz,by norm_num [origin,badgeFits],
    by norm_num [origin,badgeFits],by norm_num [origin,badgeFits],r.size⟩
  all_goals rw [e _ (by decide) (by decide),card_empty]; first | rfl | exact le_rfl

open Cut
theorem finalPrice {k : Fin 3} {P : Occurrence} (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ g h,0 ≤ V g h) (pay : Paid k n b c P V)
    (Q : ℕ → Scalar) (desc : WordCheck (Event.width k) b c V Q) :
    occurrenceCost P k n ≤ Load.unitCap k * starting (Event.width k) n false (Q 0) := by
  let R : Quotes (Fin n) := fun a => replay (Event.width k) b c V (b.val-a)
  refine (compressedCost hn hc hp nn pay R ?_ ?_).trans ?_
  · intro i j g _
    simp only [R,Nat.sub_self,replay];exact le_rfl
  · intro a h i j g _
    unfold R
    rw [show b.val-a=b.val-(a+1)+1 by omega,replay,show b.val-(b.val-(a+1)+1)=a by omega]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  let u := Event.width k
  let f (t : ℕ) := ((u-1:ℕ):ℚ)^(n-t) * Q 0 false false (origin t)
  have z : starting u n false (Q 0) = (∑ K : Finset (Fin n), f K.card) / (u:ℚ)^n := by
    rw [←powerset_univ,sum_powerset_apply_card]
    simp [starting,f,nsmul_eq_mul]
  rw [normalized,z,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  simp only [Fintype.card_fin,f,R,Nat.sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using desc.price b.val le_rfl false false (rootGroup K) (origin K.card)
    (by rw [Nat.sub_self];exact rootWindow K)
#print axioms finalPrice
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
