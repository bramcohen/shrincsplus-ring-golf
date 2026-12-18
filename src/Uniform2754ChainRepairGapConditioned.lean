import Uniform2754ChainRepairGapShortQuote
import Uniform2754ChainRepairGapFallback
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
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
#print axioms partialCost
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
