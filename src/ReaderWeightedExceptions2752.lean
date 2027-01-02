import ReaderWeightedRowSeven2752

/-! ReaderWeightedExceptions2752.md. Delete by actual multiplicity before allocation. -/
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

def allocationOutside (drop : Finset I) : Prop :=
  Allocation seven (fun (i : {i : I // i ∉ drop ∧ 0 < mass i ∧ ¬ termAt i}) k w =>
    edgeAt i.val (k,w))

theorem count_at_eq (L : Key → Answer → Prop) :
    (countAt L : ℚ) = ∑ i : I, if coveredBy L i then 0 else mass i :=
  weighted_full_grid_misses a Q input b₀ desks d f menu point complete seven L

theorem allocation_outside_misses (L : Key → Answer → Prop) (fit : Admissible seven L) :
    allocationOutside a Q input b₀ desks d f menu point complete
      (univ.filter fun i : I => ¬ coveredBy L i) := by
  unfold allocationOutside
  apply (allocation_iff _ _).mpr
  refine ⟨L, fit, ?_⟩
  intro i
  have hit : coveredBy L i.val := by
    by_contra no
    exact i.property.1 (mem_filter.mpr ⟨mem_univ _,no⟩)
  rcases hit with signalHit | ⟨k,w,edge,keep⟩
  · exact (i.property.2.2 signalHit).elim
  · exact ⟨((family i.val).tag,k),w,⟨rfl,edge⟩,keep⟩

theorem misses_le_deleted (drop : Finset I)
    (alloc : allocationOutside a Q input b₀ desks d f menu point complete drop) :
    (countAt chosen : ℚ) ≤ ∑ i ∈ drop, mass i := by
  unfold allocationOutside at alloc
  obtain ⟨L,fit,cov⟩ := (allocation_iff _ _).mp alloc
  have opt : countAt chosen ≤ countAt L :=
    (shared_seven_minimum a Q input b₀ desks d f menu point complete).choose_spec.2 L fit
  have cmp : (countAt chosen : ℚ) ≤ (countAt L : ℚ) := Nat.cast_le.mpr opt
  refine cmp.trans ?_
  rw [count_at_eq]
  have splitSum : (∑ i ∈ drop, mass i) =
      ∑ i : I, if i ∈ drop then mass i else 0 := by
    rw [← sum_filter]
    have eq : (univ.filter fun i : I => i ∈ drop) = drop := by
      ext i
      simp
    rw [eq]
  rw [splitSum]
  apply sum_le_sum
  intro i _
  have nn : 0 ≤ mass i := by
    unfold launchWeight
    positivity
  by_cases yes : coveredBy L i
  · rw [if_pos yes]
    split
    · exact nn
    · exact le_rfl
  rw [if_neg yes]
  by_cases removed : i ∈ drop
  · rw [if_pos removed]
  rw [if_neg removed]
  apply le_of_not_gt
  intro pos
  have silent : ¬ termAt i := fun h => yes (.inl h)
  obtain ⟨k,w,edge,keep⟩ := cov ⟨i,removed,pos,silent⟩
  have tag : (family i).tag = k.1 := edge.1
  apply yes
  refine .inr ⟨k.2,w,edge.2,?_⟩
  rw [tag]
  exact keep

theorem seven_exception_iff (budget : ℚ) :
    (countAt chosen : ℚ) ≤ budget ↔
      ∃ drop : Finset I, (∑ i ∈ drop, mass i) ≤ budget ∧
        allocationOutside a Q input b₀ desks d f menu point complete drop := by
  constructor
  · intro cap
    refine ⟨_,?_,allocation_outside_misses a Q input b₀ desks d f menu point complete chosen
      (shared_seven_fit a Q input b₀ desks d f menu point complete)⟩
    rw [count_at_eq] at cap
    rw [sum_filter]
    simpa only [ite_not] using cap
  · rintro ⟨drop,cap,alloc⟩
    exact (misses_le_deleted a Q input b₀ desks d f menu point complete drop alloc).trans cap

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)

theorem seven_population_allocation_iff :
    (∑ ω : S.P.space (Q - 6), ∑ x : Fin (2^128), ∑ y : Fin (2^128),
      ind (sevenMiss a Q input b₀ desks d f menu point complete chosen (ω,x,y))) ≤
        ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2^128 * 2^128)) *
          (6 * ((Q - 6 : ℕ) : ℚ) * floorQ^2) ↔
    ∃ drop : Finset I, (∑ i ∈ drop, mass i) ≤
        6 * ((Q - 6 : ℕ) : ℚ) * Fintype.card (S.P.space (Q - 6)) ∧
      allocationOutside a Q input b₀ desks d f menu point complete drop := by
  have scale (m n : ℚ) : (m * (2^128 * 2^128)) * (6 * n * floorQ^2) = 6 * n * m := by
    unfold floorQ
    ring
  rw [shared_seven_population_count, scale]
  exact seven_exception_iff a Q input b₀ desks d f menu point complete _

#print axioms seven_population_allocation_iff
#print axioms count_at_eq
#print axioms allocation_outside_misses
#print axioms misses_le_deleted
#print axioms seven_exception_iff
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
