import Uniform2754ChainRepairGapLoadLedger
import Uniform2754ChainRepairGapClipPlan
import Uniform2754ChainRepairGapClipEstimate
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
open Direct Paired.Forest

theorem RowPaid.restored {b : Fin 11} {i : Fin 63} {c cut : ℕ} {q : ℚ}
    (hi : n ≤ 73) (hj : 4*b.val+c<26) (hc : c<4)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (V : Tier → ℚ) (nn : ∀ s,0 ≤ V s)
    (test : ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
      (forecast n k (4*b.val+c) s) (V s))
    (Q : ℕ → Paired.Scalar) (D : ℕ → ℚ)
    (desc : Single.Estimate n (Event.width k) cut b c
      (fun g r => V (grouping n c g r)) Q D)
    (sum : Paired.starting (Event.width k) n false (Q 0) ≤ q) :
    RowPaid k n (4*b.val+c) i q := by
  have hu : Width (Event.width k) := by unfold Width;fin_cases k <;> decide +kernel
  exact .inr ⟨b,c,rfl,hc,hj,w,hw,V,Q,nn,test,.inr (desc.toWord hu hi hc),sum⟩

theorem restoredQuote (slip : Fin 3 → ℕ → ℚ)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → invoice k n (RepairTotal.Restored.plan k n))
    (complete : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      fullPrice k n ≤ (RepairTotal.fixed k n:ℚ)/2^20 + slip k (n-1))
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (enough : (∑ k : Fin 3,∑ i ∈ range 98,if Active k (i+1) then slip k i else 0)
      ≤ reserve) :
    largeBill (during deepRate) ≤ (1968099845/10^6:ℚ)/10^6 :=
  (charged RepairTotal.Restored.plan slip gap complete late enough).trans RepairTotal.Restored.priced
#print axioms restoredQuote
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

