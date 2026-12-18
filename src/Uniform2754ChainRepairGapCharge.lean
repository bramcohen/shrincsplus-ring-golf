import Uniform2754HighSourceEnvelope
import Uniform2754ChainRepairGapCoarse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {j : ℕ} {i : Fin 63}
theorem sumCell (k : Fin 3) (j : ℕ) (g : Ticket → ℚ)
    (stable : ∀ x y,obs k j x=obs k j y → g x=g y) :
    ∑ p : Cell k j,probability (fun x => obs k j x=p.val)*g (witnessCell p)=avg g := by
  have h (p : Cell k j) (y : Ticket) :
      Masks.ind (obs k j y=p.val) * g (witnessCell p)=
      if (⟨obs k j y,y,rfl⟩:Cell k j)=p then g y else 0 := by
    by_cases e : obs k j y=p.val
    · have t := stable y _ (e.trans (witnessCellEq p).symm)
      have yq : (⟨obs k j y,y,rfl⟩:Cell k j)=p := Subtype.ext e
      simp [Masks.ind,e,yq,t]
    have a : (⟨obs k j y,y,rfl⟩:Cell k j)≠p := fun w => e (congrArg Subtype.val w)
    simp [Masks.ind,e,a]
  unfold probability avg
  simp only [div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm]
  simp [h]

def recordFee (k : Fin 3) (n j b : ℕ) (x : Ticket) :=
  ∑ M : Fin n → Mode j,probability (history (fun a => track k x j (M a))) *
    orderedCost univ (fun a => singleFee k j (M a)) b * 2

theorem collapsed (hn : 0<n) (hj : j<26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    (b : ℕ) :
    let F := coarse k hn hj w hw
    RawGroups.rollup F.H (scaled F (coarseRate k hn hj w hw)) (mass F) b =
      avg (recordFee k n j b) := by
  have g (x y : Ticket) (h : obs k j x=obs k j y) : recordFee k n j b x=recordFee k n j b y := by
    unfold recordFee
    exact sum_congr rfl fun M _ => by simp_rw [keepTrack h]
  rw [←sumCell k j (recordFee k n j b) g]
  let F := coarse k hn hj w hw
  change (∑ p : Class n k j,mass F p * orderedCost univ
    (scaled F (coarseRate k hn hj w hw) p) b)=_
  unfold Class
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [recordFee,mul_sum]
  refine sum_congr rfl fun M _ => ?_
  have t : scaled F (coarseRate k hn hj w hw) (p,M)=(fun a => singleFee k j (M a)) :=
    funext (classFee k (witnessCell p) hn (by omega : j<44) M)
  rw [t]
  change (probability (fun x => obs k j x=p.val) *
    probability (history (fun a => track k (witnessCell p) j (M a))) * 2)*_ = _
  ring
#print axioms collapsed
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

