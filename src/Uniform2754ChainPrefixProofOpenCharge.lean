import Uniform2754ChainPrefixProofOpenCombined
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


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}


theorem localSections {I : Type} (l : 32 ≤ j) (hi : j < 34) (pg : 0 < g) (small : g ≤ 28)
    (visible : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, byWidth j g k n b x → A x b)
    (s : Ticket → Finset I) (v : ∀ x, I → LateCount.Full.Population k n j x)
    (cover : ∀ x b, A x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ) (nn : ∀ d ≤ n, 0 ≤ M d)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)

    {L : Finset Boundary} (hL : captures k n j g (L.filter (listedBoundary n))) :
    occurrenceCost (byWidth j g) k n ≤
      (∑ u ∈ L, gapAmount g (confined n M) u) * leafFactor n (j+1) := by
  apply (boundaryBill l hi g small hL visible needed s v cover _ (extendMoments s v M upper)).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  have pos (d : ℕ) : 0 ≤ confined n M d := by
    unfold confined
    split
    · exact nn d ‹_›
    exact le_rfl
  refine le_trans (sum_le_sum fun u hu => flaggedPrice g pos (mem_filter.mp hu).2) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ L) fun u _ _ =>
    mul_nonneg (flaggedNN g u) (gapShiftNN _ _ pos)

theorem groupedCharge {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (w charge : I → ℚ)
    (pg : 0 < g) {P : ℤ → ℚ} (sidesOK : certifiedSides g (1/134) P)
    {C : ℚ} (hc : 0 ≤ C)
    (env : ∀ d, gapShifted g d (fun t => ∑ i ∈ s, w i * V i t) * 134^d ≤ C)
    (bound : ∀ L : Finset Boundary, (∀ (n : ℕ), n ≤ 28 → ∀ k j,
        captures k n j g (L.filter (listedBoundary n))) →
      ∀ i ∈ s, charge i ≤ w i * ∑ u ∈ L, gapAmount g (V i) u) :
    (∑ i ∈ s, charge i) ≤ C * ∑ y ∈ possibleStarts g, P y := by
  obtain ⟨L,hL,bill⟩ := sharedDays 28 pg sidesOK
  exact (sum_le_sum (bound L hL)).trans (bulkSections s V w L g hc env bill)
#print axioms localSections
#print axioms groupedCharge
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
