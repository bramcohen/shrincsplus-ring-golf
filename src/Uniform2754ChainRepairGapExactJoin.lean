import Uniform2754ChainRepairGapExactRare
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

def lowPrice (a : Shape) (M : ℕ → ℚ) (R : ℕ) (B : ℕ → Spot → ℚ)
    (V : Finset Spot → ℚ) (p : ℚ) :=
  (∑ s∈smallSets a R,SheetMass.reuse (B s.card) (grades a s.card M) a.marks s.card * V s)
    + grades a 0 M 0 * (penalty a * p)

theorem Prefix.lowPriceBound (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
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
    value S L 1 ≤ C * lowPrice a M R B V p := by
  rw [lowPrice,mul_add,mul_sum]
  refine (valueSmall same R lo hi fresh V site).trans
    (add_le_add (sum_le_sum fun s hs => ?_) (e.rare same nc nn roll R np other))
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (e.low same nc nn roll s
    (mem_powerset.mp (mem_filter.mp hs).1) _ (b _) (sites s hs)) (vpos _ hs)
#print axioms Prefix.lowPriceBound
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

