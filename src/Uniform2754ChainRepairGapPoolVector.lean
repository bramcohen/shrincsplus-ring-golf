import Uniform2754ChainRepairGapPoolBasis
import Uniform2754ChainRepairGapPoolRoute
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
variable {i : Fin 63} {j l : ℕ} {hj : j<26} {w : WindowPlan j i}
    {hw : w.depth ≤ 11}

def VectorTicket (n : ℕ) (k : Fin 3) (hj : j<26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    (l : ℕ) (X : ℕ → ℚ) :=
  ∃ (R : ℕ) (p : ℚ) (T : Finset Layout) (b : Layout → ℕ → Spot → ℚ) (V : Finset Spot → ℚ),
    let F := emptyRoster n k hj w hw
    0 ≤ p ∧ Plan.residualTest n j w R p ∧ allKeys n k j i T ∧
    4*(R:ℤ) ≤ w.width*size w.depth ∧ (∀ s∈T,∀ k u,0 ≤ b s k u) ∧
    (∀ s∈Grouped.smallSets (geometry F) R,Plan.localPrice n j l s (V s)) ∧
    (∀ s∈Grouped.smallSets (geometry F) R,0 ≤ V s) ∧
    ∀ d ≤ n,portfolio F (pointFee d) R T b V p ≤ X d

theorem VectorTicket.apply {X M : ℕ → ℚ} {q : ℚ} (ticket : VectorTicket n k hj w hw l X)
    (nn : ∀ h,0≤M h) (z : ∀ h,n<h → M h=0)
    (bound : (∑ d ∈ range (n+1),M d*X d) ≤ q) :
    Menu n k hj w hw l M q := by
  obtain ⟨R,p,T,b,V,np,check,keys,lg,nb,site,pos,bill⟩ := ticket
  refine .inl ⟨R,p,T,b,V,np,check,keys,lg,nb,site,pos,?_⟩
  rw [portfolioVector _ _ _ _ _ _ _ z]
  refine le_trans (sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (bill _ ?_) (nn d)) bound
  exact Nat.lt_succ_iff.mp (mem_range.mp hd)
#print axioms VectorTicket.apply
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
