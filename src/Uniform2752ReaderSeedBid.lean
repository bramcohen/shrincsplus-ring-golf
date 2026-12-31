import Uniform2752ReaderProposal
import Uniform2752ReaderPanel
import Uniform2752PlayerPathPolicy

/-! The physical classifier sees the annotated history with the launch
prefix removed. Uncached seed requests always receive the floor fee.
The four padding entries do not obstruct a first seed read. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Short2755.Windows (floorQ)
open Outer.Joint.ExtMeterB.Seed Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

variable {sz : Sizes} {K : Type} (o : Message → Lookup) (back : BitVec 256)

theorem seed_ne_padding {r : Query} (h : Form r) : r ≠ padding := by
  rintro rfl
  rcases h with ⟨_, s, _⟩ | ⟨_, c, _⟩ | b
  · exact (by decide +kernel : padding.2.toNat % 2^64 ≠ 2) s
  · exact (by decide +kernel : padding.2.toNat % 256 ≠ 1) c
  · exact (by decide +kernel : padding.2.toNat % 256 ≠ 231) (bottom_low _ b)

theorem cache_short (es : History sz) {r : Query} (h : r ≠ padding) :
    cached r (history o back es) = cached r es := by
  rw [history, cached_record]
  have miss : cached r (pref back (enlarged sz)) = none := by
    simp [pref, cached, Ne.symm h]
  rw [miss]
  cases cached r es <;> rfl

def seedBid (c : Proposal sz K) : Proposal sz K := fun es rel r =>
  if Form r then silentBid 6 else c (Panel.strip es) rel r

theorem seed_first (c : Proposal sz K) (s : Snapshot sz K) (h : First s) :
    proposed padding (seedBid c) s = silentBid 6 := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · exact False.elim h
  cases t with
  | done | sign => exact False.elim h
  | ask r k =>
    change Form r ∧ cached r es = none at h
    simp [proposed, unframed h.1, seed_ne_padding h.1, h.2, seedBid, h.1]

theorem other_bid (c : Proposal (enlarged sz) K)
    (es : History sz) (rel : K × Coord → Bool)
    (r : Query) (form : ¬ Form r) (pad : r ≠ padding)
    (plain : frame r = none) (fresh : cached r es = none)
    (k : BitVec 256 → Raw (enlarged sz) Bool) :
    proposed padding (seedBid c) (some ((Raw.ask r k, history o back es), rel)) =
      c (es.map (record o)) rel r := by
  simp [proposed, plain, pad, cache_short o back es pad, fresh, seedBid, form, Panel.strip_history]

theorem first_annotated (w : RunState sz (K × Coord)) :
    First (observe (session o back w.1, w.2)) ↔ First (observe w) := by
  rcases w with ⟨⟨t, es⟩, rel⟩
  cases t with
  | done | sign => exact Iff.rfl
  | ask r k =>
    change (Form r ∧ cached r (history o back es) = none) ↔ (Form r ∧ cached r es = none)
    by_cases h : Form r
    · rw [cache_short o back es (seed_ne_padding h)]
    · simp [h]

end
end Uniform2754.Compiler.Tape.ReaderService
