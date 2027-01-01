import Uniform2752NonceSixBill
import ReaderInstalledSuffixBill2752

/-! Reader adapters for CertificateInputs2752. Let the spec determine the
paid-call family so that no second choice of base or input is made here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

variable {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {lo : 380724 ≤ Q} {hi : Q - 2 ≤ 2^127}

/-- R.13.4.3 supplies the issued field for the very same back table as R.13.5. -/
theorem certificate_issued {sel proj S} (spec : ConcreteDirectSpec a Q lo hi sel proj S) :
    letI := S.memberTab
    IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q) := by
  letI := S.memberTab
  exact issuedEvidence_of_direct S.d (bank a Q) Q (sites a Q) S.back (trials a Q)
    (messages a Q) spec.h_catalog spec.h_act_sub spec.h_excl spec.h_prod

#print axioms certificate_issued
/-- R.13.ASM for every panel in the installed projection. -/
def certificate_bounds {sel proj S} (spec : ConcreteDirectSpec a Q lo hi sel proj S) :=
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  fun b₀ => (boundsOpenOfInputs (remainingReaderHypotheses_of_spec spec) b₀).bounds

#print axioms certificate_bounds

open Short2755.Windows (castQ biasFactor)

/-- R.14.ASM for exactly the score used in certificate_bounds. -/
theorem certificate_transfer {sel proj S} (_spec : ConcreteDirectSpec a Q lo hi sel proj S) :
    letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (S.B.score a Q)) := by
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  exact S.transfer

#print axioms certificate_transfer

open Uniform2754.Compiler.Tape.ReaderService (Entry Lookup Bid)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins FibTab)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752)

/-- Requirements indexed only by information visible to the desk. The raw
source and the predicates must be fixed before choosing the projection. -/
structure VisibleRequirements (Source B : Type) where
  carry : Source → B → Carry point2752
  coins : Source → B → Coins
  pk : Source → B → PublicKey
  back : Source → B → BitVec 256
  selector : Source → B → FibTab
  opening : Source → Prop
  payload : Source → B → List (Entry images2752.sizes) → Message → Lookup →
    Option (Signature images2752.sizes) → Prop
  word : Source → B → List (Entry images2752.sizes) → Query → Option (BitVec 256) → Prop
  feasible : Source → B → List (Entry images2752.sizes) → Query → Bid → Prop
  balance : Source → B → List (Entry images2752.sizes) → Query → Bid → Prop
  marked : Source → B → List (Entry images2752.sizes) → Query → Bid → Prop

/-- Choose a single desk per tag from common visible-history witnesses.
The conclusion records alignment with the same source, including balance and marks. -/
theorem installed_source_and_projection {Source B : Type} (v : VisibleRequirements Source B)
    (s : Source)
    -- R.12.1
    (key_tree_opening_id : v.opening s)
    -- R.12.2
    (pw_consistency : (∀ b es m o, ∃ y, v.payload s b es m o y) ∧
      (∀ b es q, ∃ w, v.word s b es q w))
    -- R.12.3
    (action_feasibility : ∀ b es q, ∃ bid, v.feasible s b es q bid)
    -- R.12.4
    (balance_condition : ∀ b es q bid, v.feasible s b es q bid → v.balance s b es q bid)
    -- R.12.5
    (mark_coverage : ∀ b es q bid, v.feasible s b es q bid → v.marked s b es q bid) :
    ∃ proj : TagLeafProjection B, v.opening s ∧ ∀ b,
      proj.carry b = v.carry s b ∧ proj.coins b = v.coins s b ∧ proj.pk b = v.pk s b ∧
      (proj.desk b).back = v.back s b ∧ (proj.desk b).selector = v.selector s b ∧
      (∀ es m o, v.payload s b es m o ((proj.desk b).payload es m o)) ∧
      (∀ es q, v.word s b es q ((proj.desk b).partialWord es q)) ∧
      (∀ pg adv n g u, Uniform2754.Compiler.Tape.ReaderService.Priced (proj.desk b).quote →
        let original := (proj.leaf b).paidTag pg adv n
        let promoted := (proj.leaf b).sixLeaf.paidTag pg adv n
        original.rateSum g u ≤ promoted.rateSum g u ∧
          (original.marked g u ↔ promoted.marked g u)) ∧
      ∀ es q, let bid := (proj.desk b).bid es q;
              v.feasible s b es q bid ∧ v.balance s b es q bid ∧ v.marked s b es q bid := by
  let proj : TagLeafProjection B := ⟨v.carry s, v.coins s, v.pk s, fun b =>
    ⟨v.back s b, v.selector s b,
      fun es m o => Classical.choose (pw_consistency.1 b es m o),
      fun es q => Classical.choose (pw_consistency.2 b es q),
      fun es q => Classical.choose (action_feasibility b es q)⟩⟩
  refine ⟨proj, key_tree_opening_id, fun b => ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
  · exact fun es m o => Classical.choose_spec (pw_consistency.1 b es m o)
  · exact fun es q => Classical.choose_spec (pw_consistency.2 b es q)
  · exact fun pg adv n g u h => (proj.leaf b).sixComparison pg adv n g u h
  · intro es q
    have h := Classical.choose_spec (action_feasibility b es q)
    exact ⟨h, balance_condition b es q _ h, mark_coverage b es q _ h⟩

#print axioms installed_source_and_projection

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
