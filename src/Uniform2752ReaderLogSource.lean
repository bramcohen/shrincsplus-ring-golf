import Uniform2752ReaderLogPrice
import Uniform2752ReaderPriced
import ReaderCompletedAtoms2752
import ReaderCompletedGrid2752

/-! The single-pair law pays the full source term. All physical tests
are local to the selected completion. No lower bound on key mass is used. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Uniform2752.Machine (Replica ReaderPopulation reindexed_source_price)
open _root_.Uniform2752.Machine.Completion (Copies Halves onePair pick atom_count)

variable {K Z E I : Type} [Fintype Z] [DecidableEq K] [Fintype K]
    [Fintype E] [Nonempty E] [DecidableEq E]
    (C : E × Halves → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {p : ProbComp K} (r : Replica p) (e : ReaderPopulation (Copies C) ≃ r.I)
    (F : K → Failures) (T : Tags K Z) (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (P : T.B → PhysicalTag SignerLog.sub.sizes I) (b₀ : T.B)
    (hu : ∀ k, T.live k → usable (F k))
    (key : ∀ w j, C (w,j) → K) (keep : E → Prop)
    (fee : ∀ w j, C (w,j) → ℚ) (η : ∀ w j, C (w,j) → Prop)
    (tag : ∀ w j, C (w,j) → Option T.B) (obs : ∀ w j, C (w,j) → ReaderAtom (Q-2))

def liftPair {A : Type} (f : ∀ w j, C (w,j) → A) (ω : Copies C)
    (l u : Fin (2^128)) := pick C f (l,u) ω

theorem completed_source (low : 380724 ≤ Q) (rep : T.Represents p)
    (full : ∀ k, usable (F k) → 0 < T.mass k → T.live k) (law : Laws p F)
    (source : ∀ i, r.out (e i) = pick C key i.2 i.1)
    (stable : ∀ w j c, usable (F (key w j c)) ↔ keep w)
    (nn : ∀ w j c, 0 ≤ fee w j c + ind (η w j c))
    (off : ∀ w j c, ¬ keep w → fee w j c + ind (η w j c) = 0)
    (present : ∀ w j c, keep w → tag w j c ≠ none)
    (proposal : T.B → Proposal (enlarged SignerLog.sub.sizes) I)
    (cls : ∀ b, (P b).cls = fun _ => proposal b)
    (checks : ∀ b w j c, keep w → tag w j c = some b →
      (P b).WalkTest (machinePrograms SignerLog.sub) a
        (gameAt F T Q (slots T a Q P b₀) hu b) (obs w j c) (proposal b)
        (η w j c) (fee w j c))
    (joint : ∀ k, usable (F k) → ∀ b y,
      castQ (onePair C (fun w j c =>
        key w j c = k ∧ tag w j c = some b ∧ obs w j c = y)) ≤
        castQ (if T.tagKey b = k then T.w b else 0) *
        Pr[= y | atomLaw (Q-2) (gameAt F T Q (slots T a Q P b₀) hu b)
          (optionsAt F T Q (slots T a Q P b₀) b)])
    (count : (Fintype.card {ω : Copies C // ¬ keep ω.1} : ℚ) =
      lostMass F T * Fintype.card (Copies C)) :
    castQ (gridMean (fun ω l u => liftPair C fee ω l u + ind (liftPair C η ω l u))) ≤
      ∑ b, castQ (T.w b) * restAt F T Q (slots T a Q P b₀) hu b := by
  let U := fun ω : Copies C => keep ω.1
  let y := fun ω l u => liftPair C fee ω l u + ind (liftPair C η ω l u)
  have pos : ∀ ω l u, 0 ≤ y ω l u := fun ω l u => nn ω.1 (l,u) (ω.2 (ω.1,(l,u)))
  refine priced_source F T Q (slots T a Q P b₀) hu rep full law low
    (fun b => (P b).paid (machinePrograms SignerLog.sub) a (Q-2)) U y pos count ?_
  refine reindexed_source_price r e (fun i => addLaunch U y i.1 i.2.1 i.2.2) _ ?_ ?_
  · intro i
    unfold addLaunch
    exact add_nonneg (by split <;> decide +kernel) (pos _ _ _)
  refine walk_price F T a Q P b₀ hu (fun i => r.out (e i)) U
    (liftPair C fee) (liftPair C η) (fun i => pick C tag i.2 i.1)
    (fun i => pick C obs i.2 i.1) (by omega) ?_ ?_ ?_ proposal cls ?_ ?_
  · intro i
    rw [source]
    exact stable i.1.1 i.2 (i.1.2 (i.1.1,i.2))
  · exact fun ω l u => off ω.1 (l,u) (ω.2 (ω.1,(l,u)))
  · exact fun i => present i.1.1 i.2 (i.1.2 (i.1.1,i.2))
  · exact fun b i => checks b i.1.1 i.2 (i.1.2 (i.1.1,i.2))
  · exact fun k hk b v => atom_count C r e T rep key tag obs source k b v _ (joint k hk b v)

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
