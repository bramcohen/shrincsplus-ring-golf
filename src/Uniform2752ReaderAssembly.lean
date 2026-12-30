import Uniform2752ReaderRecord
import Uniform2752ReaderGrid
import Uniform2752SecurityImages2752
import Uniform2752MaskFirstFacts

/-! Both fields of Reader2752 from the same tag values. The remaining
path estimate must refer to the installed trial with the honest test
and to the remainder on the original service tape. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (images2752)

theorem failure_floor : ShrincsGolf.FAILURE = castQ floorQ := by
  unfold ShrincsGolf.FAILURE castQ floorQ
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

variable (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))

def preparedReader (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (domain : runDomain2752 a ⊆ D)
    {K : Type} (κ : ShrincsGolf.SecretKey → K) (fact : RowFactors (D := D) κ Ut Us Ub Uo)
    (ft : ∀ ρ sk t x, UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x)
    (rows : RowsPremise D Ut Us Ub Uo)
    {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
    (rep : T.Represents (avgKeys nu (Experiment.original D)))
    (hu : ∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k))
    (full : ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) →
        0 < T.mass k → T.live k)
    (z : Option T.B → Slot (Q-2)) (idle : (z none).service = none)
    (paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop}
    (b : GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu Usable X fee η)
    (transfer : win a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)) :
    Reader2752 a Q where
  Dm := D
  hDm := domain
  K := K
  keyRec := κ
  Ut k := Ut referenceTable (fact.rep k)
  Us k := Us referenceTable (fact.rep k)
  Ub k := Ub referenceTable (fact.rep k)
  Uo k := Uo referenceTable (fact.rep k)
  ft k := ft referenceTable (fact.rep k)
  fs k := fs referenceTable (fact.rep k)
  fb k := fb referenceTable (fact.rep k)
  fo k := fo referenceTable (fact.rep k)
  rows := by
    rw [← fact.top, ← fact.suffix, ← fact.branch, ← fact.owner]
    exact rows
  Bx := FineRecord D K
  recMap := fineMap D κ
  Msg := ShrincsGolf.Message
  C := Option T.B × Uniform2754.Compiler.Tape (Q-2)
  coin k := paired (T.xi k) (Q-2)
  v _ i := (z i.1).input
  adv _ i := (z i.1).player i.2
  amount := T.amount (fun k => usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k))
    (tagValue (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu)
  cmp := by
    unfold W2752rec
    rw [← fact.top, ← fact.suffix, ← fact.branch, ← fact.owner]
    exact prepared_comparison (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu idle
  top := grid_top (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu rep full
    (law_of_facts Ut Us Ub Uo ft fs fb fo) low hi paid b (by rw [← failure_floor]; exact transfer)

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
