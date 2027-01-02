import Uniform2754ChainRepairGapRanked
import Uniform2754ChainRepairGapResample
import Uniform2754ChainRepairGapShortQuote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
namespace Single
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
end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
namespace Single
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
end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {k : Fin 3} {n c : ℕ} {b : Fin 11} {P : Occurrence} {V : (Fin n → Status) → ℕ → ℚ}

abbrev Routes (u b : ℕ) (f : Bits 4) (g : Fin n → Status) (e : Bool) :=
  Σ d : Mask, Σ l : Labeling (needMask e d) (Fin n), Choices g u b f (role l)

def eligible (b : Fin 11) (c u : ℕ) (f : Bits 4) (g : Fin n → Status) (e : Bool)
    (y : Row (Fin n) b) (v : Routes u b.val f g e) :=
  fits c v.1 ∧ ShortMask b c v.1 (picked v.2.2) y ∧ ∀ a,admits c (picked v.2.2 a)

def menuFee (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℕ → ℚ)
    (e : Bool) (g : Fin n → Status) := avg (fun y : Row (Fin n) b =>
  ∑ v ∈ univ.filter (eligible b c u f g e y),
    branchFee u b.val c g (picked v.2.2) * V g (activeChoices (picked v.2.2)).card)

def exitBill (b : Fin 11) (c u : ℕ) (V : (Fin n → Status) → ℕ → ℚ)
    (x : Coin) : Bill (Fin n) := menuFee b c u (stencil b.val (x.1 b)) V

theorem stencilEq (z : Core k) (d : Bool) (e : Bool) (g : Fin n → Status) :
    partialBill c z b V e g =
      exitBill b c (Event.width k) V (takeChanges (z.2,d)) e g := by
  rw [exitBill,corrected]
  rfl

theorem stencilFresh (u : ℕ) :
    Fresh b.val (exitBill b c u V) := by
  intro i hi x f
  have eq : b≠i := by intro e;subst i;omega
  simp only [exitBill,Function.update_of_ne eq]

theorem stencilMean (u : ℕ) (e : Bool) (g : Fin n → Status) :
    avg (fun x => exitBill b c u V x e g) =
      avg (fun f => menuFee b c u (stencil b.val f) V e g) := by
  rw [swapMean b]
  simp only [exitBill,Function.update_self,avgConst]

theorem finiteCost (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ g h,0 ≤ V g h) (pay : Paid k n b c P V)
    (Q : Quotes (Fin n))
    (last : ∀ i j g,Limit4 b.val g →
      avg (fun f => menuFee b c (Event.width k) (stencil b.val f) V i g) ≤ Q b.val i j g)
    (step : ∀ a,a<b.val → ∀ i j g, Limit4 a g →
      avg (fun f => linear (Event.width k) a f mark4 (Q (a+1)) i j g) ≤ Q a i j g) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  refine partialCost hn hc hp nn pay
    (U:=exitBill b c (Event.width k) V) (fun z d i g _ => (stencilEq z d i g).le)
    ⟨stencilFresh _,?_,step⟩
  intro i j g p
  rw [stencilMean]
  exact last i j g p
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
