import ReaderWeightedGridClauses2752

/-! ReaderWeightedClauseTail2752.md. The choice is independent of the target. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior.ClauseTail
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X Y : Type} (clause : X → Y → Prop)

def pick (i : X) : Option Y :=
  if h : ∃ y, clause i y then some h.choose else none

theorem pick_spec (i : X) :
    match pick clause i with
    | none => ¬ ∃ y, clause i y
    | some y => clause i y := by
  unfold pick
  split
  next h => exact h.choose_spec
  next h => exact h

def retained (keep : Y → Prop) : Option Y → Prop
  | none => False
  | some y => keep y

theorem retained_hit (keep : Y → Prop) (i : X)
    (hit : retained keep (pick clause i)) : ∃ y, clause i y ∧ keep y := by
  have spec := pick_spec clause i
  cases e : pick clause i with
  | none =>
    rw [e] at hit
    exact False.elim hit
  | some y =>
    rw [e] at hit spec
    exact ⟨y, spec, hit⟩

variable [Fintype X]

def discarded (keep : Y → Prop) (weight : X → ℚ) : ℚ :=
  ∑ p ∈ univ.image (pick clause),
    if retained keep p then 0 else
      ∑ i ∈ univ.filter (fun i => pick clause i = p), weight i

theorem bound (keep : Y → Prop) (weight : X → ℚ) (covered : X → Prop)
    (nonneg : ∀ i, 0 ≤ weight i)
    (hit : ∀ i y, clause i y → keep y → covered i) :
    (∑ i, if covered i then 0 else weight i) ≤ discarded clause keep weight := by
  calc
    _ ≤ ∑ i, if retained keep (pick clause i) then 0 else weight i := by
      apply sum_le_sum
      intro i _
      by_cases ok : retained keep (pick clause i)
      · obtain ⟨y, hy, hk⟩ := retained_hit clause keep i ok
        rw [if_pos ok, if_pos (hit i y hy hk)]
      · rw [if_neg ok]
        split
        · exact nonneg i
        · exact le_rfl
    _ = _ := by
      unfold discarded
      rw [← sum_fiberwise_of_maps_to (fun i =>
        mem_image_of_mem (pick clause) (s := univ) (a := i))]
      apply sum_congr rfl
      intro p _
      by_cases ok : retained keep p
      · rw [if_pos ok]
        apply sum_eq_zero
        intro i hi
        rw [(mem_filter.mp hi).2, if_pos ok]
      · rw [if_neg ok]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2, if_neg ok]

#print axioms pick_spec
#print axioms retained_hit
#print axioms bound
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior.ClauseTail

namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf Finset
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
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

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner) (complete : SignerLog.sub.Completeness)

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
