import ReaderChargedAsk2752
import ReaderMatchedChargedViews2752

/-! The charged suffix count on an aligned row-7 desk. See ReaderChargedAsk2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open ShrincsGolf
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame opening)
open Uniform2754.Compiler.Tape
open ReaderService ReaderService.VisibleDesk
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Ask Run gridServiceP GridData)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (chargeAsk_of_r6)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
  (r6Kind opportunityKind opportunity_eligible_ask)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem matched_fee_indices {Ω V BTag : Type} [Fintype Ω] {Q q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D)
    (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω}) (ω : {ω : Ω // B.usable ω})
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf) (g : Game Answer) (u : ReaderAtom q)
    (c : Copy images2752.sizes BTag (q - 4))
    (horizon : q - 4 = Q - 6)
    (active : Finset ℕ)
    (eligible : ∀ j ∈ active, j < Q - 6 ∧ ∃ r es,
      Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) j r es ∧
        frame r = none ∧ (r = padding ∨ cached r es = none))
    (source : ∀ j < Q - 6,
      c.path j = Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) j)
    (hMatches : c.Matches leaf.desk)
    (treeEq : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tapeEq : Panel.suffix u.2.2 = c.tape)
    (digestEq : u.2.1 = c.digest)
    (lookupEq : opening (config g) u.1 u.2.1 = c.lookup) :
    active.card ≤ (row7FeeSet leaf.physical a g u).card := by
  let index : Fin (q - 4) ↪ ℕ := ⟨Fin.val,fun _ _ eq => Fin.ext eq⟩
  have incl : active ⊆ (row7FeeSet leaf.physical a g u).map index := by
    intro j hj
    obtain ⟨lt, r, es, ask, fr, cache⟩ := eligible j hj
    let i : Fin (q - 4) := ⟨j,by omega⟩
    obtain ⟨k,rel,path⟩ := ask
    have matched : Ask c.source c.tree Desk.labels j r es := ⟨k,rel,(source j lt).trans path⟩
    have fee := row7FeeSnap_of_matched_ask a leaf g u c hMatches treeEq tapeEq digestEq lookupEq
      i matched fr cache
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fee⟩,rfl⟩
  simpa only [Finset.card_map] using Finset.card_le_card incl

theorem row7FeeSet_card_of_matched {Ω V BTag : Type} [Fintype Ω] {Q q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D)
    (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω}) (ω : {ω : Ω // B.usable ω})
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf) (g : Game Answer) (u : ReaderAtom q)
    (c : Copy images2752.sizes BTag (q - 4)) (horizon : q - 4 = Q - 6)
    (upper : ∀ r ∈ (GD.U ω).cells, frame r = none)
    (source : ∀ j < Q - 6,
      c.path j = Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) j)
    (hMatches : c.Matches leaf.desk)
    (treeEq : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tapeEq : Panel.suffix u.2.2 = c.tape)
    (digestEq : u.2.1 = c.digest)
    (lookupEq : opening (config g) u.1 u.2.1 = c.lookup) :
    (r6ActiveSet B GD ω).card ≤ (row7FeeSet leaf.physical a g u).card := by
  refine matched_fee_indices B GD ω a leaf g u c horizon (r6ActiveSet B GD ω) ?_
    source hMatches treeEq tapeEq digestEq lookupEq
  intro j hj
  obtain ⟨bounded, active⟩ := Finset.mem_filter.mp hj
  have lt := Finset.mem_range.mp bounded
  exact ⟨lt, chargeAsk_of_r6 B GD ω ⟨j, lt⟩ upper active⟩

theorem row7FeeSet_card_of_opportunity {Ω V BTag : Type} [Fintype Ω] {Q q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D)
    (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω}) (ω : {ω : Ω // B.usable ω})
    (a : Adversary images2752.sizes) (leaf : ReaderLeaf) (g : Game Answer) (u : ReaderAtom q)
    (c : Copy images2752.sizes BTag (q - 4)) (horizon : q - 4 = Q - 6)
    (source : ∀ j < Q - 6,
      c.path j = Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) j)
    (hMatches : c.Matches leaf.desk)
    (treeEq : leaf.physical.tree (machinePrograms images2752) a q = c.tree)
    (tapeEq : Panel.suffix u.2.2 = c.tape)
    (digestEq : u.2.1 = c.digest)
    (lookupEq : opening (config g) u.1 u.2.1 = c.lookup) :
    ((Finset.range (Q - 6)).filter fun j => (opportunityKind B GD ω j).isSome).card ≤
      (row7FeeSet leaf.physical a g u).card := by
  refine matched_fee_indices B GD ω a leaf g u c horizon _ ?_
    source hMatches treeEq tapeEq digestEq lookupEq
  intro j hj
  obtain ⟨bounded, active⟩ := Finset.mem_filter.mp hj
  obtain ⟨k, chosen⟩ := Option.isSome_iff_exists.mp active
  exact ⟨Finset.mem_range.mp bounded, opportunity_eligible_ask B GD ω j k chosen⟩

#print axioms matched_fee_indices
#print axioms row7FeeSet_card_of_matched
#print axioms row7FeeSet_card_of_opportunity
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
