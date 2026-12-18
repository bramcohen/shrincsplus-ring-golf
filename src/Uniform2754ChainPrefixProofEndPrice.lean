import Uniform2754ChainPrefixProofInterpolate
import Uniform2754ChainPrefixProofJointCost
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}


variable {Y : Pay} {V : (Fin n → Status) → ℚ}

def quoteEnd (E : Expansion n Y) (b : Fin 11) (c u k : ℕ) (i : Bool) (a l : ℕ) :=
  max 0 (avg (fun x => interpolate E b c u k (stencil b.val x) i (fun d => if d then l else a)))

theorem charge (E : Expansion n Y) (h : Tracks b.val g w)
    (y : Dominates b u w V Y) (c : ℕ) (i j : Bool) :
    Native.last b c u V i j g ≤
      ∑ p : Pick (Fin n), weight g u b.val p * quoteEnd E b c u w.k i (load p false) (load p true) := by
  unfold Native.last
  refine le_trans (avgMono (fun x => (bound h y c i (stencil b.val x)).trans_eq
    (readout E h c u _ i))) ?_
  simp only [avgSeries,avgTimes]
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => rateNonneg ..)
  have eq : (fun d : Bool => if d then load p true else load p false) = load p := by
    funext d;cases d <;> rfl
  rw [quoteEnd,eq]
  exact le_max_right ..

theorem finePrice (hu : Width u) (E : Expansion n Y) (h : Tracks b.val g w)
    (y : Dominates b u w V Y) (c : ℕ) (i j : Bool) :
    Native.last b c u V i j g ≤
      schedule (Fine.grid n u b.val w) (quoteEnd E b c u w.k i) 0 0 :=
  (charge E h y c i j).trans (Fine.blockPrice hu b.isLt h _ (fun _ _ => le_max_left ..))

theorem coarsePrice (hu : Width u) (E : Expansion n Y) (h : Tracks b.val g w)
    (y : Dominates b u w V Y) (c : ℕ) (i j : Bool)
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k) :
    Native.last b c u V i j g ≤
      schedule (Coarse.grid n u b.val w.k r) (quoteEnd E b c u w.k i) 0 0 := by
  refine (charge E h y c i j).trans ?_
  rw [objective]
  exact Coarse.envelope hu b.isLt h r lo hi _ (fun _ _ => le_max_left ..) 0 0

#print axioms finePrice
#print axioms coarsePrice
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
