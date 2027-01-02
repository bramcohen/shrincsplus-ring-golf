import ReaderReleaseTrace2752
import Uniform2752DescentPrefix

/-! From the strict past of a read to the signed helpers in the final core.
See ReaderInstalledHistory2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Projection
  (Dig DigTab Starts frame frame_msg msg chosen askHash askSign
   askHash_ok askSign_ok empty_unsigned from_honest)
open Uniform2754.Compiler.Channel
open Uniform2752.Reader.Program (queryList queryList_cons)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
noncomputable section
attribute [local irreducible] frame msg

variable {sz : Sizes} {h : Hash} {m : Message} {z : Salt}
    {y : _root_.Alias29.Digest.Answer}
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (gathered)
open Short2755.Primary.RootGame.Alias29 (Site)
open Short2755.Primary.RootGame.Alias29.Event (Mem mem_mono)
open _root_.Alias29.U2754.Digest (Ticket Place)
open _root_.Alias29.U2754.DigestP (Point)

variable (d : Dig) (r : Starts) (T : DigTab)

theorem issued (es : History sz) {v} (hi : Event.issue m v ∈ es)
    (op : opening d r T m = some (z,y)) :
    y ∈ (historyCore d r T es).sd := by
  induction es with
  | nil => cases hi
  | cons e es ih =>
    have ok := valid d r T es
    rcases List.mem_cons.mp hi with rfl | ht
    · have ans := (askSign_ok d r T m _ ok).1.trans op
      obtain ⟨inv, touched, _, _⟩ := etouch_props d m r T _ ok
      exact ((esignLookup_props inv m touched).2.2.2.2 z y ans).2
    · exact (later d r T e ok).grows.sd y (ih ht)

def routed (P : Point) (es : History sz) (p : Place) : Set Ticket :=
  {b | ∃ m v z y, Event.issue m v ∈ es ∧ opening d r T m = some (z,y) ∧
    Short2755.Primary.RootGame.Alias29.Draw2754P.read P y = (p,b)}

theorem routed_subset (P : Point) (p : Place) {es allEvents : History sz}
    (sub : es <:+ allEvents) :
    routed d r T P es p ⊆ gathered P (historyCore d r T allEvents).sd p := by
  rintro b ⟨n, v, u, w, hv, hop, eq⟩
  exact ⟨w, issued d r T allEvents (sub.subset hv) hop, eq⟩

theorem routed_mem (P : Point) (p : Place) {es allEvents : History sz}
    (sub : es <:+ allEvents) (k : Fin 3) (A : ℕ → ℕ) {j : ℕ} {i : Site} {e : ℕ}
    (atRead : Mem k (fun t : ↥(routed d r T P es p) => t.val) A j i e) :
    Mem k (fun t : ↥(gathered P (historyCore d r T allEvents).sd p) => t.val) A j i e :=
  mem_mono k _ _ A (fun t : ↥(routed d r T P es p) =>
    ⟨⟨t.val, routed_subset d r T P p sub t.property⟩, rfl⟩) atRead

#print axioms issued
#print axioms routed_subset
#print axioms routed_mem
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
