import Uniform2752NonceWinnerConcrete
import Uniform2752NonceWinnerEvidence
import ReaderSourceObservation2752

/-! WinnerGridCounts2752. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)

attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

variable
    (f : OwnerInputs (Member (F a Q input) (tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)))
    (ordered : letI := S.memberTab; orderedData S.d (offerInputs input f) = S.d)


open _root_.Uniform2752.Reader.SourceObservation (gridObs observation_count)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (ReaderAtom atomLaw gameAt optionsAt)

theorem event_cast {I Y : Type} (X : Finset I) (obs : I → Y)
    (U : Finset Y) (d : ℚ) (hd : 0 ≤ d) :
    castQ (((X.filter fun i => obs i ∈ U).card : ℚ) / d) =
      ∑ y ∈ U, castQ (((X.filter fun i => obs i = y).card : ℚ) / d) := by
  have parts : (X.filter fun i => obs i ∈ U).card =
      ∑ y ∈ U, (X.filter fun i => obs i = y).card := by
    have maps : ∀ i ∈ X.filter (fun i => obs i ∈ U), obs i ∈ U :=
      fun _ hi => (Finset.mem_filter.mp hi).2
    rw [Finset.card_eq_sum_card_fiberwise maps]
    refine Finset.sum_congr rfl fun y hy => congrArg Finset.card ?_
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hy⟩, h.2⟩⟩
  rw [parts, Nat.cast_sum, Finset.sum_div]
  unfold castQ
  rw [Rat.cast_sum]
  apply ENNReal.ofReal_sum_of_nonneg
  intro y _
  exact Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) hd)

theorem installed_rows :
    let V := S.winnerSpec f ordered
    letI := V.memberTab
    letI : Nonempty (Fin V.dk.N) := V.neFin
    let T := (tg a Q input sel).T
    IssuedEvidence V.rows Q (sites a Q) V.back (trials a Q) ∧
    PaidInactiveSuccess (winnerData input S.d f (bank a Q) Q) (offerInputs input f)
      (bank a Q) Q (sites a Q) V.back (trials a Q) ∧
    (Fintype.card {ω : V.P.space (Q - 6) // ¬ V.B.usable ω} : ℚ) =
      lostMass (F a Q input) T * Fintype.card (V.P.space (Q - 6)) ∧
    ∀ (b₀ b : T.B) (U : Finset (ReaderAtom (Q - 2))),
    castQ ((((univ.filter fun i : PairGrid (V.P.space (Q - 6)) =>
        gridTag (F := F a Q input) T a (domain a Q) Q (Fin V.dk.N) V.P V.tagRow i = some b).filter
      fun i => gridObs (F := F a Q input) T a (domain a Q) Q (Fin V.dk.N) V.P V.obsHead i ∈ U).card : ℚ) /
      ((Fintype.card (V.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128))) =
    ∑ y ∈ U, castQ (T.w b) * Pr[= y | atomLaw (Q - 2)
      (gameAt (F a Q input) T Q (slots T a Q panels b₀) (tg a Q input sel).hu b)
      (optionsAt (F a Q input) T Q (slots T a Q panels b₀) b)] := by
  intro V inst ne T
  letI := S.memberTab
  letI : Nonempty (Fin V.dk.N) := V.neFin
  have e := winnerEvidence input S.d f (bank a Q) Q (sites a Q) V.back (trials a Q) (messages a Q)
  refine ⟨e.1, e.2, V.count, ?_⟩
  intro b₀ b U
  rw [event_cast _ (gridObs (F := F a Q input) T a (domain a Q) Q (Fin V.dk.N) V.P V.obsHead) U
    ((Fintype.card (V.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) (by positivity)]
  refine sum_congr rfl fun y _ => ?_
  exact observation_count (F a Q input) T a (domain a Q) Q (Fin V.dk.N) V.P
    (slots T a Q panels b₀) (tg a Q input sel).hu V.tagRow V.obsHead (V.rowCount b₀) V.hRows b y

#print axioms event_cast
#print axioms installed_rows
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
