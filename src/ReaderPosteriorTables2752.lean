import ReaderQuarterShift2752
import ReaderInstalledMessage2752
import ReaderPosteriorCount2752

/-! Cleaned tables for the posterior decoder. See ReaderPosteriorStatements2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (msg_low)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_mask)
open scoped Classical
noncomputable section
set_option autoImplicit false

def msgCoordinates : Finset Query :=
  (Finset.univ : Finset (Salt × Message)).image (fun rm => msg rm.1 rm.2)

variable {D : Finset Query}

def spliceMsg (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    Tables D :=
  fun q => if held : q.val ∈ msgCoordinates then dummy ⟨q.val, held⟩ else h q

def cleanTab (h : Tables D) : Tables D :=
  fun q => if q.val.2.toNat % 256 = 3 then 0 else Uniform2752.Reader.PM.mask h q

theorem cleanTab_phiShift (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h : Tables D) :
    cleanTab (phiShift D book S h) = cleanTab h := by
  funext q
  unfold cleanTab
  rw [phiShift_mask]

theorem cleanTab_spliceMsg (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    cleanTab (spliceMsg h dummy) = cleanTab h := by
  funext q
  by_cases low : q.val.2.toNat % 256 = 3
  · simp [cleanTab, low]
  · have off : q.val ∉ msgCoordinates := by
      intro held
      unfold msgCoordinates at held
      obtain ⟨rm, _, atq⟩ := Finset.mem_image.mp held
      have eq := congrArg (fun x : Query => x.2.toNat % 256) atq
      exact low (eq.symm.trans (msg_low rm.2 rm.1))
    simp [cleanTab, low, Uniform2752.Reader.PM.mask, spliceMsg, off]


open Alias29.U2752 (legacy2752)
open Alias29.U2752.PacketClassifier (classifyQuery classify_chain classify_msg)
open Alias29.U2752.OfferClass (offerOf)
open Alias29.U2752.MaskClasses (row2752 kindRow htOfKind offerAddr2752 placeOf offerOf_class)
open Alias29.U2754.Images (Bank RawTable)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows (endpoint q_end stop topPacket failure)
open Uniform2752.Reader.FocusedOwner (E)
open Uniform2752.Reader.FocusedFoot (focusedFoot)
open Uniform2752.Reader.PaidCylinder (paidBase)

private theorem framed_row_none (q : Query) (framed : classifyQuery q = .framed) :
    row2752 q = none := by
  have noOffer : offerOf q = none := by
    cases h : offerOf q with
    | none => rfl
    | some value =>
      obtain ⟨n, e⟩ := offerOf_class h
      rw [framed] at e
      cases e
  simp [row2752, kindRow, framed, htOfKind, offerAddr2752, noOffer, placeOf]

private theorem paidFoot_not_framed (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (h : Tables D) (d : D)
    (need : focusedFoot (paidFootPolicy hb input) E h d) :
    classifyQuery d.val ≠ .framed := by
  intro framed
  have rowNone := framed_row_none d.val framed
  unfold focusedFoot at need
  rcases need with extra | ends | first | top | suffix | branch | owner
  · exact extra
  · obtain ⟨l, n, hl, i, j, eq⟩ := ends
    change endpoint hb l n i j = d at eq
    rw [← eq] at framed
    change classifyQuery (q_end l n i j) = .framed at framed
    unfold q_end at framed
    rw [classify_chain _ _ _ hl (by unfold stop; split <;> omega)] at framed
    cases framed
  · unfold Uniform2752.Reader.Prep.Measure.Policy.firstLayer at first
    obtain ⟨j, eq, _⟩ := first
    have topKind := j.property
    rw [eq, framed] at topKind
    exact topKind
  · unfold Uniform2752.Reuse.Mask.LogRows.Step.need at top
    obtain ⟨t, _, _, _, j, eq, _⟩ := top
    have rowSome : row2752 d.val = some (.top t) := by
      rw [← eq]
      exact j.property
    rw [rowNone] at rowSome
    cases rowSome
  · unfold Uniform2752.Reuse.Mask.LogRows.Step.need at suffix
    obtain ⟨s, _, _, _, j, eq, _⟩ := suffix
    have rowSome : row2752 d.val = some (.suffix s) := by
      rw [← eq]
      exact j.property
    rw [rowNone] at rowSome
    cases rowSome
  · unfold Uniform2752.Reuse.Mask.LogRows.Step.need at branch
    obtain ⟨b, _, _, _, j, eq, _⟩ := branch
    have rowSome : row2752 d.val = some (.branch b) := by
      rw [← eq]
      exact j.property
    rw [rowNone] at rowSome
    cases rowSome
  · obtain ⟨p, _, localRead⟩ := owner
    unfold Uniform2752.Reader.FocusedFoot.localNeed at localRead
    obtain ⟨j, eq, _⟩ := localRead
    have rowSome : row2752 d.val = some (.leaf p) := by
      rw [← eq]
      exact j.property
    rw [rowNone] at rowSome
    cases rowSome

/-- Replacing the framed message answers does not change the paid failure mask. -/
theorem paid_failure_splice (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (h : Tables D)
    (dummy : ↥msgCoordinates → BitVec 256)
    (r r' : RawTable) (sk sk' : SecretKey) :
    failure hb (paidBase hb input) (r, sk, h) =
      failure hb (paidBase hb input) (r', sk', spliceMsg h dummy) := by
  refine paid_failure_eq hb input h (spliceMsg h dummy) ?_ r r' sk sk'
  intro d need
  have off : d.val ∉ msgCoordinates := by
    intro member
    unfold msgCoordinates at member
    obtain ⟨rm, _, eq⟩ := mem_image.mp member
    apply paidFoot_not_framed hb input h d need
    rw [← eq]
    exact classify_msg rm.1 rm.2
  simp only [spliceMsg, dif_neg off]


open _root_.Alias29.Digest (Answer)
open Alias29.U2752 (SignerLog)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Uniform2752.Reader.Prep (Draw)
open Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open Uniform2752.Reader.QuarterShift (phiShiftEquiv)
open Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀ decisions)

/-- The per-base count for the paid selector with the concrete quarter
shift and the product posterior decoder. -/
theorem paid_quarter_posterior_same
    {A K X : Type} [Fintype A] [Fintype K] [Fintype X]
    [Nonempty A] [Nonempty K] [Nonempty X]
    (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : (forwardLeaves D hb (paidBase hb input)).2.2.LiveLeaf
      (fun k => usable (failure hb (paidBase hb input) k)) → Draw)
    (a : Adversary SignerLog.sub.sizes)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (U : RawTable → Tables D → (Loc → BitVec 256) → Bool)
    (dec : RawTable → Tables D → (Loc → BitVec 256) → BitVec 256 → Option Answer)
    (words : RawTable → Tables D → Salt × Message → BitVec 256)
    (dk : DecodedKernel (fun b h (x : (Loc → BitVec 256) × A × K × X × Option FibTab) =>
      posteriorProductWt (U b h) (dec b h) (words b h) x))
    (b : PosteriorBase a) (l : Bool) :
    let C := paidBase hb input
    let T := (tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel).T
    Fintype.card {e : Rows T a D (Fin dk.N) //
      rowBase T a D (Fin dk.N) e = b ∧ oldEligible (failure hb C) T a D (Fin dk.N) e = l} =
    Fintype.card {e : Rows T a D (Fin dk.N) //
      rowBase T a D (Fin dk.N) e = b ∧
      decide (usable (decisions hb C
        (phiShift D book (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2).1 e.2.2.1))) = l} :=
  paid_decoded_same D hb input sel a dk Prod.fst (phiShiftEquiv D book)
    (dk.posterior_seed_card U dec words) b l

#print axioms paid_quarter_posterior_same

#print axioms paid_failure_splice

#print axioms cleanTab_phiShift
#print axioms cleanTab_spliceMsg
end
end Uniform2752.Reader.ConcreteKernel
