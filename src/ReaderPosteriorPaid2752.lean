import ReaderPosteriorTables2752
import ReaderMeasureMask2752
import ReaderFocusedFoot2752
import Uniform2752NoncePaidBase

/-! The normalized paid decisions are unchanged by message splicing.
See ReaderPaidMessageFoot2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.OfferClass (offerOf)
open _root_.Alias29.U2752.MaskClasses (inG row2752 kindRow htOfKind offerAddr2752 placeOf)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classify_msg)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame_msg msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2752.Reader.FocusedFoot (focusedFoot focused_replace)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.Prep.Measure (Policy)
open Uniform2752.Reuse.Mask (Addr layoutDeep)
open Uniform2752.Reuse.Mask.LogRows (Replacement endpoint_fixed top_fixed decisions)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {D : Finset Query}

def posteriorPaidPolicy (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) : Policy D :=
  ⟨hb, paidBase hb input, Uniform2752.Reader.Prep.Measure.Owner.zeroExit, focusedEntry input,
    fun _ => False⟩

theorem fixed_off_msg (d : ↥D) (held : d ∈ (layoutDeep D).fixed) :
    d.val ∉ msgCoordinates := by
  intro member
  obtain ⟨rm, _, eq⟩ := mem_image.mp member
  change inG (classifyQuery d.val) at held
  rw [← eq, classify_msg] at held
  exact held

theorem row_off_msg {q : Query} {addr : Addr}
    (row : row2752 q = some addr) :
    q ∉ msgCoordinates := by
  intro member
  obtain ⟨rm, _, eq⟩ := mem_image.mp member
  have noOffer : offerOf (msg rm.1 rm.2) = none := by
    simp [offerOf, frame_msg]
  have noRow : row2752 (msg rm.1 rm.2) = none := by
    simp [row2752, classify_msg, kindRow, htOfKind, offerAddr2752, noOffer, placeOf]
  rw [← eq, noRow] at row
  contradiction

theorem posteriorPaidFoot_off_msg (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (h : Tables D) (d : ↥D)
    (held : focusedFoot (posteriorPaidPolicy hb input) FocusedOwner.E h d) :
    d.val ∉ msgCoordinates := by
  rcases held with extra | chain | first | top | suffix | branch | owner
  · exact extra.elim
  · obtain ⟨l, n, hl, i, j, rfl⟩ := chain
    exact fixed_off_msg _ (endpoint_fixed hb l n hl i j)
  · obtain ⟨j, rfl, _⟩ := first
    exact fixed_off_msg _ (top_fixed j)
  · obtain ⟨a, t, c, _, j, rfl, _⟩ := top
    exact row_off_msg j.property
  · obtain ⟨a, t, c, _, j, rfl, _⟩ := suffix
    exact row_off_msg j.property
  · obtain ⟨a, t, c, _, j, rfl, _⟩ := branch
    exact row_off_msg j.property
  · obtain ⟨p, _, j, rfl, _, _⟩ := owner
    exact row_off_msg j.property

theorem paidDecisions_spliceMsg (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    decisions hb (paidBase hb input) (spliceMsg h dummy) = decisions hb (paidBase hb input) h := by
  have same (d : ↥D)
      (held : focusedFoot (posteriorPaidPolicy hb input) FocusedOwner.E h d) :
      h d = spliceMsg h dummy d := by
    rw [spliceMsg, dif_neg (posteriorPaidFoot_off_msg hb input h d held)]
  have replaced : Replacement hb (paidBase hb input) h (spliceMsg h dummy) :=
    focused_replace (posteriorPaidPolicy hb input) FocusedOwner.E h (spliceMsg h dummy) same
  exact replaced.mask_eq.symm

#print axioms fixed_off_msg
#print axioms row_off_msg
#print axioms posteriorPaidFoot_off_msg
#print axioms paidDecisions_spliceMsg
end
end Uniform2752.Reader.ConcreteKernel
