import ReaderWeightedClauseTail2752
import ReaderSharedGridPrice2752

/-! ReaderWeightedRowSeven2752.md. Minimize the actual number of misses. -/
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
local notation "silentMass" => fun i => if terminalSignal a Q input b₀ desks i then (0 : ℚ) else mass i
local notation "tailCost" => fun L : Key → Answer → Prop =>
  ClauseTail.discarded (copyClause a Q input b₀ desks seven) (fun p => L p.1 p.2) silentMass

local notation "BaseGrid" => PairGrid (S.P.space (Q - 6))
local notation "candidate" => launchCandidate a Q input b₀ desks d f menu point complete

def sevenMiss (L : Key → Answer → Prop) (z : BaseGrid) : Prop :=
  (∃ live : S.B.usable z.1, candidate ⟨z,live⟩) ∧
    ¬ gridCovered a Q input b₀ desks d f menu point complete seven L z

local notation "miss" => sevenMiss a Q input b₀ desks d f menu point complete

def sevenMissCount (L : Key → Answer → Prop) : ℕ :=
  (univ.filter (miss L)).card

local notation "countAt" => sevenMissCount a Q input b₀ desks d f menu point complete

theorem shared_seven_minimum :
    ∃ L : Key → Answer → Prop, Admissible seven L ∧
      ∀ U, Admissible seven U → countAt L ≤ countAt U := by
  let realizes := fun n : ℕ => ∃ L : Key → Answer → Prop, Admissible seven L ∧ countAt L = n
  have possible : ∃ n, realizes n :=
    ⟨_,fun _ _ => False,fun _ => FitsRow.empty 7,rfl⟩
  obtain ⟨L,fit,eq⟩ := Nat.find_spec possible
  refine ⟨L,fit,?_⟩
  intro U valid
  rw [eq]
  exact Nat.find_min' possible ⟨U,valid,rfl⟩

def sharedSevenTargets : Key → Answer → Prop :=
  (shared_seven_minimum a Q input b₀ desks d f menu point complete).choose

local notation "chosen" => sharedSevenTargets a Q input b₀ desks d f menu point complete

theorem shared_seven_fit : Admissible seven chosen :=
  (shared_seven_minimum a Q input b₀ desks d f menu point complete).choose_spec.1

theorem shared_seven_capacity (k : Key) :
    ((univ.filter (chosen k)).card : ℚ) ≤ 2^256 * physicalCap 7 :=
  shared_seven_fit a Q input b₀ desks d f menu point complete k

theorem shared_seven_test (hQ : 6 ≤ Q)
    (matched :
      letI := S.memberTab
      ∀ i, (paidCopy S.d (bank a Q) Q (family i)).Matches (leafs (family i).tag).desk) :
    ReaderLeaf.rowTest pg a (Q - 2) leafs
      (fun z : LiveGrid => (family (idx z)).tag) (fun z => (family (idx z)).game) obs
      (fun z : LiveGrid => gridCovered a Q input b₀ desks d f menu point complete seven chosen z.val)
      seven (sharedInstalledFee a Q input b₀ desks d f menu point complete) := by
  let sets := fun b E q => univ.filter (chosen (b,E,q))
  have eq : (fun k : Key => fun w => w ∈ sets k.1 k.2.1 k.2.2) = chosen := by
    funext k w
    exact propext (mem_filter.trans (and_iff_right (mem_univ w)))
  have test := shared_grid_row7Test a Q input b₀ desks d f menu point complete hQ matched
    sets (fun b E q => shared_seven_capacity a Q input b₀ desks d f menu point complete (b,E,q))
  rw [eq] at test
  exact test


theorem shared_seven_competitor (U : Key → Answer → Prop) (fit : Admissible seven U) :
    let marked := gridCovered a Q input b₀ desks d f menu point complete seven chosen
    ((univ.filter fun z : BaseGrid =>
      (∃ live : S.B.usable z.1, candidate ⟨z,live⟩) ∧ ¬ marked z).card : ℚ) ≤
      (tailCost) U := by
  intro marked
  have opt : countAt chosen ≤ countAt U :=
    (shared_seven_minimum a Q input b₀ desks d f menu point complete).choose_spec.2 U fit
  exact le_trans (Nat.cast_le.mpr opt)
    (weighted_clause_tail a Q input b₀ desks d f menu point complete seven U)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)

theorem shared_seven_population_count (L : Key → Answer → Prop) :
    (∑ ω : S.P.space (Q - 6), ∑ x : Fin (2^128), ∑ y : Fin (2^128),
      ind (miss L (ω,x,y))) = (countAt L : ℚ) := by
  calc
    _ = ∑ z : BaseGrid, ind (miss L z) := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      unfold ind
      rw [← sum_filter]
      simp only [sevenMissCount, sum_const, nsmul_eq_mul, mul_one]

theorem shared_seven_population_iff :
    (∑ ω : S.P.space (Q - 6), ∑ x : Fin (2^128), ∑ y : Fin (2^128),
      ind (miss chosen (ω,x,y))) ≤
        ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2^128 * 2^128)) *
          (6 * ((Q - 6 : ℕ) : ℚ) * floorQ^2) ↔
    ∃ L : Key → Answer → Prop, Admissible seven L ∧
      countAt L ≤ 6 * (Q - 6) * Fintype.card (S.P.space (Q - 6)) := by
  have scale (m n : ℕ) :
      ((m : ℚ) * (2^128 * 2^128)) * (6 * (n : ℚ) * floorQ^2) =
      ((6 * n * m : ℕ) : ℚ) := by
    push_cast
    unfold floorQ
    ring
  rw [shared_seven_population_count, scale, Nat.cast_le]
  constructor
  · exact fun h => ⟨chosen, shared_seven_fit a Q input b₀ desks d f menu point complete, h⟩
  · rintro ⟨L,fit,cap⟩
    have opt : countAt chosen ≤ countAt L :=
      (shared_seven_minimum a Q input b₀ desks d f menu point complete).choose_spec.2 L fit
    exact opt.trans cap

#print axioms shared_seven_population_count
#print axioms shared_seven_population_iff
#print axioms shared_seven_minimum
#print axioms shared_seven_fit
#print axioms shared_seven_capacity
#print axioms shared_seven_test
#print axioms shared_seven_competitor
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
