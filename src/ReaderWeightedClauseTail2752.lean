import ReaderWeightedGridClauses2752
import ReaderFiniteClauses2752

/-! ReaderWeightedClauseTail2752.md. The choice is independent of the target. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf Finset
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs gridRow gridSuffix)
open Short2755.Primary.RootGame.Alias29.External.Stopped (signal)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank sites trials)
open ReaderService.MarkCapacity
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000
set_option synthInstance.maxHeartbeats 220000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness)

local notation "S" => seededSharedPopulation a Q input desks b₀ d f menu point complete
local notation "T" => seededTags a Q input
local notation "R" => Fin (decoded a Q input).N
local notation "D" => domain a Q
local notation "I" => SeededMember a Q input × Tp (Q - 6)
local notation "BaseGrid" => PairGrid (S.P.space (Q - 6))
local notation "LiveGrid" => {z : BaseGrid // S.B.usable z.1}
local notation "family" => seededCopies a Q input b₀ desks
local notation "pg" => machinePrograms images2752

def copyClause (row : T.B × ReaderLeaf.DeskKey → Fin 14)
    (i : I) (p : (T.B × ReaderLeaf.DeskKey) × Answer) : Prop :=
  let x := family i
  let leaf := tagLeaf (seededRecord a Q input) desks x.tag
  let u := paidAtom Q family (seededPaidPrefix a Q input) i
  x.tag = p.1.1 ∧
    leaf.eligibleAnswer pg a (Q - 2) x.game u (fun k => row (x.tag,k)) p.1.2 p.2

def terminalSignal (i : I) : Prop :=
  let x := family i
  let leaf := tagLeaf (seededRecord a Q input) desks x.tag
  let u := paidAtom Q family (seededPaidPrefix a Q input) i
  signal x.game ((leaf.paidTag pg a (Q - 2)).terminalCore x.game u)

local notation "mass" => launchWeight a Q input b₀ desks d f menu point complete
local notation "silentMass" => fun i => if terminalSignal a Q input b₀ desks i then (0 : ℚ) else mass i
local notation "candidate" => launchCandidate a Q input b₀ desks d f menu point complete

theorem weighted_clause_tail
    (row : T.B × ReaderLeaf.DeskKey → Fin 14)
    (targets : T.B × ReaderLeaf.DeskKey → Answer → Prop) :
    let marked := gridCovered a Q input b₀ desks d f menu point complete row targets
    ((univ.filter fun z : BaseGrid =>
      (∃ live : S.B.usable z.1, candidate ⟨z,live⟩) ∧ ¬ marked z).card : ℚ) ≤
      ClauseTail.discarded (copyClause a Q input b₀ desks row)
        (fun p => targets p.1 p.2) silentMass := by
  intro marked
  let covered := copyCovered a Q input b₀ desks row targets
  have signalHit (i : I) (hs : terminalSignal a Q input b₀ desks i) : covered i :=
    Or.inl hs
  have reduce : (∑ i : I, if covered i then 0 else mass i) =
      ∑ i : I, if covered i then 0 else (silentMass) i := by
    apply sum_congr rfl
    intro i _
    by_cases hs : terminalSignal a Q input b₀ desks i
    · simp only [if_pos (signalHit i hs)]
    · simp only [if_neg hs]
  have count := weighted_full_grid_misses a Q input b₀ desks d f menu point complete row targets
  refine le_trans (le_of_eq (Eq.trans count reduce)) ?_
  apply ClauseTail.bound (covered := covered)
  · intro i
    split
    · exact le_rfl
    · unfold launchWeight
      positivity
  · intro i p hp kept
    have tag : (family i).tag = p.1.1 := hp.1
    have target : targets ((family i).tag,p.1.2) p.2 := by
      rw [tag]
      exact kept
    exact Or.inr ⟨p.1.2,p.2,hp.2,target⟩

#print axioms weighted_clause_tail
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
