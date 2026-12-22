import Uniform2754CompleteSizes
import Uniform2754ChainLateProofRegions
import Uniform2754ChainLateProofFirst

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {k : Fin 3} {n j : ℕ}

/-- Apply the terminal guard to the cover selected by the residual
partition. The candidate size set does not assume that a second
selector picks the same cover. -/
theorem residualLeaf (hj : Ordinary2754.interior j) (m : Fin 8)
    (F : Ticket → ℕ → ℚ)
    (pay : ∀ x l, l ∈ sizes n 11 m.succ →
      probability (bySize k x j 11 l (Full.prior (n:=n) k j x)) ≤ F x l) :
    occurrenceCost (Sizes.group j m) k n ≤ Load.unitCap k *
      (avg (fun x => ∑ l ∈ sizes n 11 m.succ, F x l) * leafFactor n (j+1)) := by
  let s := sizes n 11 m.succ
  let E := eligible k j 11 s (Full.prior (n:=n) k j)
  have hi : j < 46 := lt_of_le_of_lt hj.2 (by decide)
  have cap (b : Bucket n) :
      probability (fun x => Sizes.group j m k n b x) ≤ probability (E b) * leafFactor n (j+1) := by
    apply leaf b (eligibleExposed hi s b (Full.observed b)) hi
    intro x e
    obtain ⟨l,⟨full,xs,p,rfl⟩,low,high,eq⟩ := Sizes.selected hj e
    have cl : classOf xs.length = m.succ := by
      apply Fin.ext
      rw [Fin.val_succ]
      change min 8 (xs.length-3) = m.val+1
      omega
    exact ⟨⟨xs.length,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,high⟩,
      cl,capacity p le_rfl⟩,full.1.2,xs,p,rfl⟩,full.1.1.2⟩
  rw [occurrenceCost,avgTimes]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  refine (avgMono cap).trans ?_
  simp_rw [mul_comm (probability _),avgTimes]
  rw [mul_comm (avg _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold leafFactor; positivity)
  unfold probability
  rw [swapAvg (fun b x => Masks.ind (E b x))]
  apply avgMono
  intro x
  exact bucketUnion _ s (fun l => bySize k x j 11 l (Full.prior (n:=n) k j x))
    (F x) (fun b e => e) (pay x)

/-- The raw prefix moments suffice for the terminal-only alternative. -/
theorem residualProjection (hj : Ordinary2754.interior j) (hn : 0 < n)
    (m : Fin 8) (k : Fin 3) :
    occurrenceCost (Sizes.group j m) k n ≤ Load.unitCap k *
      (avg (fun x => ∑ l ∈ sizes n 11 m.succ, (templates 11 l).card *
        ∑ H ∈ Full.regions k hn (lt_of_le_of_lt hj.2 (by decide)) x,
          (Full.representative k hn (lt_of_le_of_lt hj.2 (by decide)) x H).price (degree 11 l)) *
        leafFactor n (j+1)) := by
  have hi : j < 44 := lt_of_le_of_lt hj.2 (by decide)
  refine residualLeaf hj m _ ?_
  intro x l _
  exact Full.earlier (Full.regions k hn hi x) (Full.representative k hn hi x) l
    (Full.prior (n:=n) k j x) le_rfl (by have := hj.2; omega) (Full.regionCover k hn hi x)

#print axioms residualProjection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
