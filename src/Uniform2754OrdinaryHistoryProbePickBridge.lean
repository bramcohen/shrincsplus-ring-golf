import Uniform2754OrdinaryHistoryProbePickBound
import Uniform2754OrdinaryHistoryProbeOwnerFull
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
open Wide.History2754
variable {D H : Type} [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H]
  [Fintype N] [DecidableEq N]

theorem packetBound (start : H → Choice) (b : H → Run) (early late : Chart) (f : Job D H)
    (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Full (D ⊕ early.D) late.D (↥(Assignment.common start b)) (↥(Assignment.extra start b)) → Fin (n+1) → BidRow I p w q)
    (realize : ∀ y,packet start b early late f y ≤ direct v C (a y))
    (size : Fintype.card N + (n+1) ≤ 78)
    (g : (D ⊕ early.D) → Cost) (L : List (D ⊕ early.D)) (h : L.Nodup) (all : L.toFinset=univ)
    {m : (↥(Assignment.common start b)) → ℚ} {z : (↥(Assignment.common start b)) → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset late.D → ℕ → ℕ → Prices)
    (proof : ∀ B : Finset late.D,∀ r ∈ range (Fintype.card (D ⊕ early.D)+1),
      ∀ x ∈ Assignment.rows (univ : Finset (D ⊕ early.D)) (↥(Bᶜ)) (↥B) (↥(Assignment.common start b)) (↥(Assignment.extra start b)) r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (whole (a (Assignment.pack B x))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = (∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L) :
    (∑ x : Named D early.D late.D start b,packet start b early late f x) ≤
    ∑ B : Finset late.D,∑ r ∈ range (Fintype.card (D ⊕ early.D)+1),
    (∏ i,(C i).M) * mix (L.map g)
      (Assignment.bill (Fintype.card (D ⊕ early.D)) (Fintype.card late.D - B.card) B.card (Fintype.card (↥(Assignment.extra start b)))
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card N)) i)) 0 := by
  exact (sum_le_sum (fun y _ => realize y)).trans
    (fullFlat v tot low left right C a size g L h all part R proof)

#print axioms packetBound
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
