import Uniform2752NoncePublicIndex
import Uniform2752NonceTrackProgress
import Uniform2752NonceAcrossIndex

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner (Height)
open Stores.Owner.Heap (endAt limitAt Drawn)
open Cache (Slot)
open Alias29.U2752.LogCap.OwnerPass (credit)
open Alias29.U2752.LogHeads.Append (Accept)
open OwnerMatched (request)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {x : Paid} {oracle : Hash} {s t u v b d e g : MachineState} {h : Height}
  {A c : ℕ → ℕ} {L : Finset (Slot h)} {j n k r : ℕ}

theorem prependTrack {i m o : ℕ} (walk : PublicWalk x.h oracle x.p s t u v i)
    (tail : TrackBudget L x oracle e g u v (m+credit u) (o+credit v)) :
    TrackBudget L x oracle e g s t (m+i+credit s) (o+i+credit t) := by
  obtain ⟨l,one,lt⟩ := walk.physicalRun
  obtain ⟨r,two,rt⟩ := walk.publicRun
  rw [walk.left.quiet.cost,walk.right.quiet.cost] at tail
  exact tail.prepend one (two (fun z : Slot h => z ∈ L)) (fun _ hx => hx)
    (TrackBudget.quietBound lt (Nat.le_refl _)) (TrackBudget.quietBound rt (Nat.le_refl _))

theorem ContextFor.trackIndexed {D : MenuRelation} [MenuMoves D] {B : ℕ}
    (ctx : ContextFor D h x.p s t) (eq : h = height x.p)
    (answers : JoinAnswers x.h oracle x.p) (ok : Sound A c L s t) (heads : HeadRoom s) (dir : Directory A c s t)
    (l : MatchedRow h A c b s j n k r) (m : MatchedRow h A c d t j n k r)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26)
    (one : Control x s) (two : Control x t) (keep : Held e g s t) (enough : 4 ≤ B)
    (next : ∀ {u v}, Held e g u v → Control x u → Control x v →
      Stores.OwnerOffer.count u = Stores.OwnerOffer.count s →
      (∃ stage q val, Pending h A c j s stage (x.h (request s)) ∧
        Terminal h A c stage j q ∧ Linked h stage u j q val) →
      IndexedPairFor D h A c L x.p s t u v j n (k+r+1) →
      TrackBudget L x oracle e g u v (B+credit u) (B+credit v)) :
    TrackBudget L x oracle e g s t (B+2613+credit s) (B+2613+credit t) := by
  obtain ⟨i,o,enter,st⟩ := ctx.publicChild ok x.h answers l m child draw room same
  have tables := dir.pending ctx.desc st l.space m.space
  obtain ⟨items,ends,table,live,keys⟩ := tables j child
  have head := headUpdate heads st.left.unchanged
  obtain ⟨u,v,walk,lu,rv,out,yes,no⟩ := publicWrite x.h x.p head st.sound.book.frames child
    st.first st.second st.low st.high (st.context.desc.head child) st.left.roomAfter table
    (fun i y hy => (live i y hy).index st.sound.book.left child) oracle
  suffices tail : TrackBudget L x oracle e g u v (B+3+credit u) (B+3+credit v) from
    by rw [show B+2613 = B+3+2568+42 by omega]; exact prependTrack enter (prependTrack walk tail)
  by_cases accept : Accept i (items (childTag (x.h (request s)))) 256
  · obtain ⟨pc,changed⟩ := yes accept
    obtain ⟨save,⟨q',val,term,link⟩,pair⟩ := st.publicAccepted x.h l m draw head tables table live keys lu rv out accept pc changed oracle
    exact prependTrack save (next (save.held (walk.held (enter.held keep)))
      (pair.left.control one) (pair.right.control two)
      (save.left.quiet.number.trans (walk.left.quiet.number.trans enter.left.quiet.number))
      ⟨_,q',val,st.left,term,link⟩ pair)
  · have size : 3 < h.count := by cases h <;> decide
    have pc := (no accept).1
    exact trackMiss (st.left.miss eq one (l.active (by omega)) lu out.left pc)
      (st.right.miss eq two (m.active (by omega)) rv out.right (out.pc.trans pc))
      (by omega) (by omega)

#print axioms prependTrack
#print axioms ContextFor.trackIndexed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
