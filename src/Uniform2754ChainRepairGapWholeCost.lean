import Uniform2754ChainRepairGapDetailedWindow
import Alias29ContactsPairKron
import Uniform2754ChainRepairGapWholeRaw
import Alias29ContactsPairCertificate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {r : H → Choice} {w : Window} {m : Mask}

def trim (w : Window) : Window := { w with x:=min 4 w.x,y:=min 4 w.y,z:=min 4 w.z }

theorem Describes.small (d : Describes b g w) : Fits b g (trim w) := by
  have t (a i) (h : badgeFits a i) : within (min 4 a) i := by
    unfold badgeFits at h
    unfold within
    omega
  refine ⟨d.reach.1,d.k,?_,?_,?_,d.tx,d.ty,d.tz,t _ _ d.capX,t _ _ d.capY,t _ _ d.capZ,?_⟩
  · rw [d.x];rfl
  · rw [d.y];rfl
  · exact min_le_min le_rfl d.z
  have := d.size
  simp only [trim];omega

theorem deferral (g : H → Status) (m : Mask) {f : Bits 4} {l : Labeling m H}
    (x : Choices g u b f (role l)) :
    (∏ j,basePrice (picked x j) false) =
      (∏ j,basePrice (picked x j) (mark4 (picked x) j)) * discount m := by
  have d (a : H → Choice) (j : H) :
      basePrice (a j) false = basePrice (a j) (mark4 a j) * (if four a j then 4 else 1) := by
    by_cases e : four a j
    · have h := e.1
      have dd : (a j).shape≠.dark := by
        generalize a j=q at h ⊢
        cases q with
        | plain r => exact (plainSmall r h).elim
        | muted i o b => simp [Choice.shape]
      simp [basePrice,mark4,e,dd,prepaid,h]
    simp [mark4,e]
  simp_rw [d (picked x)]
  rw [prod_mul_distrib]
  refine congrArg (_ * ·) ?_
  rw [←prod_filter]
  unfold discount
  split
  · rename_i h
    obtain ⟨a,t⟩ := existsFour (picked x) ((actualFour x).mpr h)
    have eq : univ.filter (four (picked x))={a} := by
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun y => onlyFour x j a y.2 t,fun e => e.symm ▸ ⟨mem_univ _,t⟩⟩
    rw [eq,prod_singleton]
  rename_i h
  have eq : univ.filter (four (picked x))=∅ := eq_empty_iff_forall_notMem.mpr
    (fun j y => h ((actualFour x).mp ⟨j,(mem_filter.mp y).2.1⟩))
  rw [eq,prod_empty]
end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {w : Window} {m : Mask} {p : Pick H} {f : Bits 4}

theorem wholeRead (d : Mask) (V : ℕ → ℚ) (h : Describes b g w)
    (v : weight g u b p ≠ 0) :
    wholeBase g u b f m (fun r z => avg (fun t => Masks.ind (matchesMask b d r z t)) *
      V (stays r)) p =
      readPrice (Fintype.card H) b (matrixPower u b (Fintype.card H) w.k (load p) m f false d) V /
        discount m := by
  have eq := sumEq v h.small m f false d V
  change sumRaw _ _ _ _ _ _ _ _ = readPrice _ _ (matrixPower _ _ _ w.k _ _ _ _ _) _ at eq
  rw [←eq]
  unfold wholeBase sumRaw
  simp only [sum_div]
  refine sum_congr rfl fun l _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  have pos : discount m ≠ 0 := by unfold discount;split <;> norm_num
  rw [rawNormal,deferral]
  split
  · field_simp
  simp

def wholeRow (u b q : ℕ) (w : Window) (i j : Bool) (F : Scalar) (x : Bits 4) (n : Bool → ℕ) :=
  ∑ d : Mask,let m := needMask i d
    readPrice q b (matrixPower u b q w.k n m (stencil b x) false d)
      (fun s => F (pending d) (paid j d) (projectedWindow w q (w.k+n false+n true) s m)) /
      discount m / (radix b:ℚ)^q

theorem wholeStep (i j : Bool) (h : Describes b g w) {F : Scalar} {L : Local H}
    (next : ∀ i j g w, Describes (b+1) g w → L i j g ≤ F i j w) :
    avg (fun x => linear u b x mark4 L i j g) ≤
      ∑ p,weight g u b p * avg (fun x => wholeRow u b (Fintype.card H) w i j F x (load p)) := by
  rw [wholeMean]
  apply sum_le_sum
  intro p _
  by_cases e : weight g u b p=0
  · simp [e]
  refine mul_le_mul_of_nonneg_left (avgMono fun x => ?_)
    (prod_nonneg fun _ _ => rateNonneg ..)
  refine (wholeCompress h x i j p e next).trans (le_of_eq ?_)
  unfold wholeRow wholeOriented
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  exact congrArg (· / _) (wholeRead d (fun s => F (pending d) (paid j d)
    (projectedWindow w (Fintype.card H) (w.k+load p false+load p true) s (needMask i d))) h e)
end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
