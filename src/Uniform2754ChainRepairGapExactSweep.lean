import Uniform2754ChainRepairGapExactJoin
import Uniform2754ChainRepairGapRoster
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
open AnyCut.Grouped
variable {j : ℕ} {i : Fin 63} {J : Type} [DecidableEq J] (F : Roster n k j i J)

def BillAt (a : Grouped.Shape) (n j l R : ℕ) (M : ℕ → ℚ) (p q : ℚ) :=
  ∃ (B : ℕ → Spot → ℚ) (V : Finset Spot → ℚ),
    (∀ n u,0 ≤ B n u) ∧
    (∀ s∈smallSets a R,∀ u∈a.marks,(∑ z∈s,SheetMass.slotRate a.y u z) ≤ B s.card u) ∧
    (∀ s∈smallSets a R,Plan.localPrice n j l s (V s)) ∧ (∀ s∈smallSets a R,0 ≤ V s) ∧
    lowPrice a M R B V p ≤ q

theorem smallSweep (d : Tariff F) {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b,RawGroups.rollup F.H (scaled F d) (mass F) b ≤ C*M b)
    (R : ℕ) {l : ℕ} (lo : 29 ≤ n) (hi : n ≤ 73)
    (fresh : ∀ z,∀ b, l ≤ b → loose b (entry F z).d.Q ∧ ∀ i,loose b ((entry F z).d.A i))
    {p : ℚ} (np : 0 ≤ p)
    (other : ∀ z,(entry F z).d.residualPrice R ≤
      (entry F z).d.prior * (∏ i,(entry F z).d.uplift i) * p)
    (T : Finset Layout) (sub : ∀ z,key F z∈T)
    (V : Layout → ℚ) (cost : ∀ s∈T,BillAt (geom F s) n j l R M p (V s)) :
    Grouped.value univ (entry F) 1 ≤ C * ∑ s∈T,V s := by
  rw [Grouped.value,←sum_fiberwise_of_maps_to (fun z _ => sub z :
    ∀ z∈univ,key F z∈T),mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨B,Y,b,sites,site,pos,e⟩ := cost s hs
  exact ((source F d s).lowPriceBound (matchKey F s) nc nn roll R lo hi (fun z _ => fresh z)
    B b sites Y site pos np (fun z _ => other z)).trans (mul_le_mul_of_nonneg_left e nc)
#print axioms smallSweep
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

