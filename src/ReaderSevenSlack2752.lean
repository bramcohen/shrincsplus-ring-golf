import ReaderWeightedExceptions2752

/-! ReaderSevenSlack2752.md. Split points only after fixing the common targets. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (F)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain sites)
open ReaderService ReaderService.MarkCapacity
open CappedWriter (programs)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 240000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : SignerLog.sub.Completeness)

local notation "S" => seededSharedPopulation a Q input desks b₀ d f menu point complete
local notation "T" => seededTags a Q input
local notation "R" => Fin (decoded a Q input).N
local notation "D" => domain a Q
local notation "LiveGrid" => {z : PairGrid (S.P.space (Q - 6)) // S.B.usable z.1}
local notation "family" => seededCopies a Q input b₀ desks
local notation "idx" => sharedGridCopy a Q input b₀ desks d f menu point complete
local notation "leafs" => tagLeaf (seededRecord a Q input) desks
local notation "pg" => machinePrograms images2752
local notation "obs" => fun z : LiveGrid => gridObs (F := F a Q input) T a D Q R S.P S.obsHead z.val

local notation "Key" => T.B × ReaderLeaf.DeskKey
local notation "seven" => fun _ : Key => (7 : Fin 14)
local notation "mass" => launchWeight a Q input b₀ desks d f menu point complete
local notation "I" => SeededMember a Q input × Tp (Q - 6)
local notation "termAt" => terminalSignal a Q input b₀ desks
local notation "coveredBy" => copyCovered a Q input b₀ desks seven
local notation "edgeAt" => copyClause a Q input b₀ desks seven
local notation "countAt" => sevenMissCount a Q input b₀ desks d f menu point complete
local notation "chosen" => sharedSevenTargets a Q input b₀ desks d f menu point complete

theorem split_grid_card {X : Type} (E : Finset X) (B : ℕ) (δ : ℚ) (nn : 0 ≤ δ) :
    (E.card : ℚ) ≤ B + δ ↔
      ∃ L : Finset X, L ⊆ E ∧ L.card ≤ B ∧ ((E \ L).card : ℚ) ≤ δ := by
  constructor
  · intro cap
    by_cases h : E.card ≤ B
    · refine ⟨E,Subset.rfl,h,?_⟩
      simpa using nn
    · have le : B ≤ E.card := by omega
      obtain ⟨L,sub,sz⟩ := exists_subset_card_eq le
      refine ⟨L,sub,sz.le,?_⟩
      rw [card_sdiff_of_subset sub, sz, Nat.cast_sub le]
      exact sub_le_iff_le_add'.mpr cap
  · rintro ⟨L,sub,sz,rem⟩
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at rem
    exact (sub_le_iff_le_add'.mp rem).trans (add_le_add (Nat.cast_le.mpr sz) le_rfl)

local notation "BaseGrid" => PairGrid (S.P.space (Q - 6))
local notation "candidate" => launchCandidate a Q input b₀ desks d f menu point complete
local notation "markedAtGrid" => gridCovered a Q input b₀ desks d f menu point complete seven chosen
local notation "budget" => 6 * (Q - 6) * Fintype.card (S.P.space (Q - 6))

def missedPoints : Finset BaseGrid :=
  univ.filter (sevenMiss a Q input b₀ desks d f menu point complete chosen)

local notation "missed" => missedPoints a Q input b₀ desks d f menu point complete

theorem seven_slack_iff (δ : ℚ) (nn : 0 ≤ δ) :
    (∃ drop : Finset I, (∑ i ∈ drop, mass i) ≤ ((budget : ℕ) : ℚ) + δ ∧
      allocationOutside a Q input b₀ desks d f menu point complete drop) ↔
    ∃ L : Finset BaseGrid, L ⊆ missed ∧ L.card ≤ budget ∧
      ((missed \ L).card : ℚ) ≤ δ := by
  rw [← seven_exception_iff]
  exact split_grid_card missed budget δ nn

theorem seven_split_covers (L : Finset BaseGrid) (z : LiveGrid) (hit : candidate z) :
    markedAtGrid z.val ∨ z.val ∈ L ∨ z.val ∈ missed \ L := by
  by_cases covered : markedAtGrid z.val
  · exact .inl covered
  by_cases left : z.val ∈ L
  · exact .inr (.inl left)
  exact .inr (.inr (mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,⟨z.property,hit⟩,covered⟩,left⟩))

theorem seven_split_candidate (L : Finset BaseGrid) (sub : L ⊆ missed)
    (z : BaseGrid) (mem : z ∈ L ∨ z ∈ missed \ L) :
    (∃ live : S.B.usable z.1, candidate ⟨z,live⟩) ∧ ¬ markedAtGrid z := by
  have hz : z ∈ missed := mem.elim (fun m => sub m) (fun m => (mem_sdiff.mp m).1)
  exact (mem_filter.mp hz).2

#print axioms split_grid_card
#print axioms seven_slack_iff
#print axioms seven_split_covers
#print axioms seven_split_candidate
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
