import Uniform2754ChainRepairGapShortQuote
import Uniform2754ChainRepairGapRanked
import Uniform2754ChainRepairGapResample
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
open Cut
namespace Single
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
section
variable {k : Fin 3} {n b : ℕ} {z : Core k} {T : Tail (Fin n)} {Y : Bill (Fin n)}

def loose (b : ℕ) (z : Core k) (T : Tail (Fin n)) (Y : Bill (Fin n)) : Bill (Fin n) :=
  fun e g => if Limit4 b g then Y e g else
    ∑ a : Fin n → Core k,∑ r,entered (routeOf k z) b T b r e (routeOf k ∘ a)

theorem rankLoose (lo : ∀ e a r,0 ≤ T e a r)
    (hi : ∀ e g,Limit4 b g → 0 ≤ Y e g)
    (pass : ∀ (r : Ranks (Fin n)) (e : Bool) (S A : Fin n → Finset (Core k)) (M : Fin n → ℚ) (g : Fin n → Status), Limit4 b g →
      (∀ a, Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b (M a) (g a)) →
      ∑ x∈Fintype.piFinset S,entered (routeOf k z) b T b r e (routeOf k ∘ x) ≤ (∏ a,M a)*Y e g) :
    Ranked k z b T (loose b z T Y) := by
  have pos (x : Fin n → Core k) (e : Bool) (r : Ranks (Fin n)) :=
    enteredPos (routeOf k z) b lo b r e (routeOf k ∘ x)
  refine ⟨lo,?_,?_⟩
  · intro e g
    unfold loose
    split
    · exact hi _ _ (by assumption)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos ..
  intro r e S A M g u
  unfold loose
  split
  · exact pass r e S A M g (by assumption) u
  let V := ∑ a : Fin n → Core k,∑ t,entered (routeOf k z) b T b t e (routeOf k ∘ a)
  have nn : 0 ≤ V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos ..
  have mass (a) : ((S a).card:ℚ) ≤ M a := totalHistory (widthOK k) z.1.isLt (u a).carry.exact
  refine le_trans (b := ∑ _x∈Fintype.piFinset S,V) (sum_le_sum fun x _ => ?_) ?_
  · refine (single_le_sum (f:=fun t => entered (routeOf k z) b T b t e (routeOf k ∘ x))
      (fun _ _ => pos ..) (mem_univ r)).trans ?_
    exact single_le_sum (f:=fun a => ∑ t,entered (routeOf k z) b T b t e (routeOf k ∘ a))
      (fun _ _ => sum_nonneg fun _ _ => pos ..) (mem_univ x)
  rw [sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun a _ => mass a)) nn
#print axioms rankLoose
end

variable {k : Fin 3} {n c : ℕ} {b : Fin 11} {P : Occurrence} {V : (Fin n → Status) → ℕ → ℚ}

def partialBill (c : ℕ) (z : Core k) (b : Fin 11) (V : (Fin n → Status) → ℕ → ℚ) :
    Bill (Fin n) := fun e g => avg (shortQuote c z b V e g)

theorem conditioned (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ g h,0 ≤ V g h) (pay : Paid k n b c P V) (z : Core k) :
    let T := resample k n (4*b.val+c) P z
    Ranked k z b.val T (loose b.val z T (partialBill c z b V)) := by
  intro T
  refine rankLoose (resamplePos P z) ?_ ?_
  · intro e g _
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (branchPos ..) (nn ..)) (by positivity)
  intro r e S A M g p u
  have h := avgMono (fun y => partialPaid hn hc hp u p nn pay e y r)
  rw [avgTimes] at h
  refine le_trans (le_of_eq ?_) h
  unfold T
  simp_rw [fixedAvg]
  unfold priorCell avg
  rw [sum_comm (s:=univ) (t:=Fintype.piFinset S),sum_div]
  exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]

theorem partialCost (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ g h,0 ≤ V g h) (pay : Paid k n b c P V)
    {U : Coin → Bill (Fin n)} {Q : Quotes (Fin n)}
    (projection : ∀ z : Core k, ∀ d j g,
      Limit4 b.val g → partialBill c z b V j g ≤ U (takeChanges (z.2,d)) j g)
    (t : Table (Event.width k) b.val U Q) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  have q : b.val=(4*b.val+c)/4 := by omega
  refine assembleRanks k n b.val (4*b.val+c) (by omega) q P (resamplePoint q P hp)
    (conditioned hn hc hp nn pay) ?_ t
  intro z d j g l
  rw [loose,if_pos l]
  exact projection z d j g l
#print axioms partialCost
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
