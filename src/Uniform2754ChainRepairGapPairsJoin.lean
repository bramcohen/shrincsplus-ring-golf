import Uniform2754ChainRepairGapPairsLow
import Uniform2754ChainRepairGapExactRegion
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


namespace Grouped
open GapEdges
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

def pairPrice (a : Shape) (w : Finset Spot) (M : ℕ → ℚ) (R : ℕ) (B : ℕ → Spot → ℚ)
    (V : Finset Spot → ℚ) (p : ℚ) :=
  (∑ s∈smallSets a R,SheetMass.reuse (B s.card) (pairRate a w s.card M) (GapEdges.survivors a.marks w) s.card * V s)
    + pairRate a w 0 M 0 * (penalty a * p)

theorem Prefix.pairPriceBound (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
    {w : Finset Spot} (ident : ∀ t∈S,GapEdges.seen (L t).listed=w)
    {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ C*M b)
    (R : ℕ) {l : ℕ} (lo : 29 ≤ n) (hi : n ≤ 73)
    (fresh : ∀ t∈S,∀ b, l ≤ b → loose b (L t).d.Q ∧ ∀ i,loose b ((L t).d.A i))
    (B : ℕ → Spot → ℚ) (b : ∀ n u,0 ≤ B n u)
    (sites : ∀ s∈smallSets a R,∀ u∈a.marks,(∑ z∈s,SheetMass.slotRate a.y u z) ≤ B s.card u)
    (V : Finset Spot → ℚ) (site : ∀ s∈smallSets a R,Plan.localPrice n j l s (V s))
    (vpos : ∀ s∈smallSets a R,0 ≤ V s)
    {p : ℚ} (np : 0 ≤ p)
    (other : ∀ t∈S,(L t).d.residualPrice R ≤
      (L t).d.prior * (∏ i,(L t).d.uplift i) * p) :
    value S L 1 ≤ C * pairPrice a w M R B V p := by
  rw [pairPrice,mul_add,mul_sum]
  refine (valueSmall same R lo hi fresh V site).trans
    (add_le_add (sum_le_sum fun s hs => ?_) (e.pairedRare same ident nc nn roll R np other))
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (e.pairedLow same ident nc nn roll s
    (mem_powerset.mp (mem_filter.mp hs).1) _ (b _) (sites s hs)) (vpos _ hs)

def matchesFor (a : Shape) := a.marks.toFinset.powerset.filter (GapEdges.legal a.marks)
def sharpPrice (a : Shape) (M : ℕ → ℚ) (R : ℕ) (B : ℕ → Spot → ℚ)
    (V : Finset Spot → ℚ) (p : ℚ) :=
  ∑ w∈matchesFor a,pairPrice a w M R B V p

theorem Prefix.sharpPriceBound (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
    {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ C*M b)
    (R : ℕ) {l : ℕ} (lo : 29 ≤ n) (hi : n ≤ 73)
    (fresh : ∀ t∈S,∀ b, l ≤ b → loose b (L t).d.Q ∧ ∀ i,loose b ((L t).d.A i))
    (B : ℕ → Spot → ℚ) (b : ∀ n u,0 ≤ B n u)
    (sites : ∀ s∈smallSets a R,∀ u∈a.marks,(∑ z∈s,SheetMass.slotRate a.y u z) ≤ B s.card u)
    (V : Finset Spot → ℚ) (site : ∀ s∈smallSets a R,Plan.localPrice n j l s (V s))
    (vpos : ∀ s∈smallSets a R,0 ≤ V s)
    {p : ℚ} (np : 0 ≤ p)
    (other : ∀ t∈S,(L t).d.residualPrice R ≤
      (L t).d.prior * (∏ i,(L t).d.uplift i) * p) :
    value S L 1 ≤ C * sharpPrice a M R B V p := by
  have sub (t : I) (ht : t∈S) : GapEdges.seen (L t).listed∈matchesFor a := by
    have k := (GapEdges.plan (L t).d).matching
    have h : (L t).listed.map forget=a.marks := (same _ ht).2.2.2
    rw [h] at k
    exact mem_filter.mpr ⟨mem_powerset.mpr k.1,k⟩
  rw [value,←sum_fiberwise_of_maps_to sub,sharpPrice,mul_sum]
  refine sum_le_sum fun w _ => ?_
  let D := S.filter (fun t => GapEdges.seen (L t).listed=w)
  have ds : D ⊆ S := filter_subset ..
  exact (e.restrict ds).pairPriceBound (fun t h => same t (ds h))
    (fun _ h => (mem_filter.mp h).2) nc nn roll R lo hi (fun t h => fresh t (ds h))
    B b sites V site vpos np (fun t h => other t (ds h))
#print axioms Prefix.sharpPriceBound
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
