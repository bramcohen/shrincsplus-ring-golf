import Uniform2752ReaderPhysicalUniform
import R3uFacts2752
import ReaderOwnerIssue2752

namespace Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2754.Shortage (profile loss bill bill16 bill32 bill64)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.CapRowBounds (deltaCap rowMod label120)
open Uniform2752.Reuse.Mask (OwnerRow DrawSplit OwnerFacts)
open DirectRows (strictHit matchOffer listSeries refusal)
open ShrincsGolfCandidate.Match (pr pr_or pr_equiv pr_fst)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows
attribute [local irreducible] layoutDeep

variable {D : Finset Query} (hb : Alias29.U2754.Images.Bank.book ⊆ D)
    (C : Calls D) (p : Digest.Place) (x : D → Ans)
structure ActualOrder where
  sp : DrawSplit ((layoutDeep D).leaf.J p)
  root : (sp.N → Ans) → Root
  ovf : (sp.N → Ans) → Prop
  small : pr (fun z => ¬ (root z).Good 0 ∨ ((root z).Good 0 ∧ ovf z)) ≤
    (Uniform2753.CountScreen.Rates.loss 0 : ℝ)
  run : ∀ v : (layoutDeep D).leaf.J p → Ans, let z := (sp.equiv v).1
    (root z).Good 0 → ¬ ovf z →
    lost (strictHit (ownerCarry hb C p x)) (matchOffer (ownerCarry hb C p x))
      (fun j => BitVec.ofFin ((sp.equiv v).2 j)) ((root z).order 0) 14 = false →
    C.ownerExitOne p (ownerCarry hb C p x) v

def actualOwner (o : ActualOrder hb C p x) : OwnerFacts (Uo₀ hb C) p x := by
  refine ownerOfOrders (Uo₀ hb C) p x o.sp (ownerCarry hb C p x) o.root o.ovf o.small ?_
  intro v
  rw [nb_install hb C p x v]
  exact fun good clear hit => ⟨rfl, o.run v good clear hit⟩

#print axioms actualOwner
end
end Uniform2752.GiveUp.LogRows.Orders

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reuse.Mask.LogRows

open _root_.Uniform2752.GiveUp.LogRows.Orders (ActualOrder actualOwner)
open Short2755.Primary.RootGame.FitsCert (P Branch Tail)

section
variable (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))

def decisionRows : RowsPremise D Ut Us Ub Uo :=
  let B₀ := (Fin 412 → Prop) × (Tail → Prop) × (Branch → Prop) × (P → Prop)
  let record : RawTable × Experiment.Seed D → B₀ := fun k =>
    (fun t => (Ut k.1 k.2.1).W t k.2.2,
     fun s => (Us k.1 k.2.1).W s k.2.2,
     fun b => (Ub k.1 k.2.1).W b k.2.2,
     fun p => (Uo k.1 k.2.1).W p k.2.2)
  let K := avgKeys nu (Experiment.original D)
  { B₀ := B₀
    record := record
    bt := fun v => v.1
    bs := fun v => v.2.1
    bb := fun v => v.2.2.1
    bo := fun v => v.2.2.2
    rec_top := fun _ _ _ _ => Iff.rfl
    rec_suffix := fun _ _ _ _ => Iff.rfl
    rec_branch := fun _ _ _ _ => Iff.rfl
    rec_owner := fun _ _ _ _ => Iff.rfl
    B := B₀
    keep := id
    joint := (fun k => (k, record k)) <$> K
    joint_fst := by
      rw [Functor.map_map]
      change id <$> K = K
      exact id_map K
    rec_keep := by
      intro z hz
      rw [support_map] at hz
      obtain ⟨k, _, rfl⟩ := hz
      rfl }

#print axioms decisionRows
end

theorem recordedUniform {I : Type} (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (C : LogRows.Calls D) :
    let hb := (log_book_sub a).trans domain
    ∀ (runs : RecordedZeros C) (orders : ∀ p x, ActualOrder hb C p x)
      {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
      (rep : T.Represents (avgKeys nu (Experiment.original D)))
      (hu : ∀ k, T.live k → usable (LogRows.failure hb C k))
      (full : ∀ k, usable (LogRows.failure hb C k) → 0 < T.mass k → T.live k)
      (panels : T.B → PhysicalTag SignerLog.sub.sizes I)
      {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
      {η : Ω → Fin (2^128) → Fin (2^128) → Prop} (b : T.B),
      GridBounds (LogRows.failure hb C) T Q (slots T a Q panels b) hu Usable X fee η →
      logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X) →
      ∃ r : LogReader a Q, UniformRows r := by
  intro hb runs orders
  exact physicalUniform a Q low hi D domain C
    (recordedTop C hb runs) (recordedSuffix C hb runs) (recordedBranch C hb runs)
    (fun p x => actualOwner hb C p x (orders p x))
    (decisionRows D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))

#print axioms recordedUniform
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
