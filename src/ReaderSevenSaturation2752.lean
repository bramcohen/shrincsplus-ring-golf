import ReaderWeightedExceptions2752

/-! ReaderSevenSaturation2752.md. Every edge of a positive miss needs an overfull support. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open _root_.Alias29.U2752 (legacy2752 images2752)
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
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 240000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness)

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

local notation "missedSet" => univ.filter (fun i : I => ¬ coveredBy chosen i)

theorem seven_no_extension (i : I) (pos : 0 < mass i) (missed : ¬ coveredBy chosen i)
    (U : Key → Answer → Prop) (valid : Admissible seven U)
    (preserve : ∀ j : I, 0 < mass j → ¬ termAt j → coveredBy chosen j → coveredBy U j) :
    ¬ coveredBy U i := by
  intro added
  have alloc : allocationOutside a Q input b₀ desks d f menu point complete
      (missedSet.erase i) := by
    unfold allocationOutside
    apply (allocation_iff _ _).mpr
    refine ⟨U,valid,?_⟩
    intro j
    have hit : coveredBy U j.val := by
      by_cases same : j.val = i
      · rw [same]
        exact added
      apply preserve j.val j.property.2.1 j.property.2.2
      by_contra no
      exact j.property.1 (mem_erase.mpr ⟨same,mem_filter.mpr ⟨mem_univ _,no⟩⟩)
    rcases hit with sig | ⟨k,w,edge,keep⟩
    · exact (j.property.2.2 sig).elim
    · exact ⟨((family j.val).tag,k),w,⟨rfl,edge⟩,keep⟩
  have bound := misses_le_deleted a Q input b₀ desks d f menu point complete _ alloc
  have total : (countAt chosen : ℚ) = ∑ j ∈ missedSet, mass j := by
    rw [count_at_eq, sum_filter]
    simp only [ite_not]
  have mem : i ∈ missedSet := mem_filter.mpr ⟨mem_univ _,missed⟩
  rw [total, ← add_sum_erase _ _ mem] at bound
  exact (not_lt_of_ge bound) (lt_add_of_pos_left _ pos)

def sevenSupport (k : Key) (w : Answer) : Prop :=
  ∃ i : I, 0 < mass i ∧ ¬ termAt i ∧ edgeAt i (k,w)

local notation "supportAt" => sevenSupport a Q input b₀ desks d f menu point complete

theorem seven_missed_overfull (i : I) (pos : 0 < mass i) (missed : ¬ coveredBy chosen i)
    (k : Key) (w : Answer) (edge : edgeAt i (k,w)) :
    2^256 * physicalCap 7 < ((univ.filter (supportAt k)).card : ℚ) := by
  by_contra! fits
  let U := fun (l : Key) => if l = k then supportAt l else chosen l
  have valid : Admissible seven U := by
    intro l
    by_cases eq : l = k
    · subst l
      simpa only [U, if_pos rfl] using (show FitsRow 7 (supportAt k) from fits)
    · simpa only [U, if_neg eq] using
        (shared_seven_fit a Q input b₀ desks d f menu point complete l)
  have keep (j : I) (hj : 0 < mass j) (quiet : ¬ termAt j) (hit : coveredBy chosen j) :
      coveredBy U j := by
    rcases hit with sig | ⟨l,v,ev,yes⟩
    · exact .inl sig
    refine .inr ⟨l,v,ev,?_⟩
    unfold U
    split
    · exact ⟨j,hj,quiet,rfl,ev⟩
    · exact yes
  apply seven_no_extension a Q input b₀ desks d f menu point complete i pos missed U valid keep
  refine .inr ⟨k.2,w,edge.2,?_⟩
  have tag : (family i).tag = k.1 := edge.1
  rw [tag]
  change U k w
  rw [show U k = supportAt k from if_pos rfl]
  exact ⟨i,pos,fun sig => missed (.inl sig),edge⟩

def overfullOnly (i : I) : Prop :=
  ¬ termAt i ∧ ∀ k w, edgeAt i (k,w) →
    2^256 * physicalCap 7 < ((univ.filter (supportAt k)).card : ℚ)

theorem seven_overfull_bound :
    (countAt chosen : ℚ) ≤
      ∑ i ∈ univ.filter (overfullOnly a Q input b₀ desks d f menu point complete), mass i := by
  rw [count_at_eq, sum_filter]
  apply sum_le_sum
  intro i _
  have nn : 0 ≤ mass i := by
    unfold launchWeight
    positivity
  by_cases hit : coveredBy chosen i
  · rw [if_pos hit]
    split
    · exact nn
    · exact le_rfl
  rw [if_neg hit]
  split
  · exact le_rfl
  next no =>
    apply le_of_not_gt
    intro pos
    exact no ⟨fun sig => hit (.inl sig),
      seven_missed_overfull a Q input b₀ desks d f menu point complete i pos hit⟩

#print axioms seven_no_extension
#print axioms seven_missed_overfull
#print axioms seven_overfull_bound
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
