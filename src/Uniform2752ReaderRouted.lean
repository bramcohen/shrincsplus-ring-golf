import Uniform2752ReaderHistoryLinks
import Uniform2752ReaderQuotes

/-! The route classifier sees the annotated suffix of this very run.
Every costly proposed tick comes from a plain first read. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Route
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed ReadLog Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local irreducible] frame
variable {sz : Sizes} (s : Route sz) (d : Desk sz) (o : Message → Lookup) (b : BitVec 256)

def tickWith (f : Bid → ℕ) (w : RunState sz (Empty × Coord)) :=
  f (proposed padding (seedBid (d.withActions s.quote).quote)
    (observe (session o b w.1, w.2)))

private theorem ask_view (q : Query) (k : BitVec 256 → Raw sz Bool)
    (es : History sz) (r : Empty × Coord → Bool) :
    observe (session o b (Raw.ask q k,es),r) =
      some ((Raw.ask q (fun w => encodedTree (k w)), history o b es),r) := rfl

variable (f : Bid → ℕ)

private theorem fresh_tick (q : Query) (k : BitVec 256 → Raw sz Bool)
    (es : History sz) (r : Empty × Coord → Bool)
    (plain : Plain q) (fresh : cached q es = none) :
    s.tickWith d o b f ((.ask q k,es),r) =
      f (s.quote (es.map (annotate o)) q).bid := by
  unfold tickWith
  dsimp only
  rw [ask_view, d.read_action s.quote o b es r q plain.2.2 plain.2.1 plain.1 fresh]

private theorem expensive (zero : f (silentBid 0) ≤ 1) (six : f (silentBid 6) ≤ 1)
    (stop : f (silentBid 11) ≤ 1) (w : RunState sz (Empty × Coord)) (h : ¬ s.tickWith d o b f w ≤ 1) :
    ∃ q k es r, w = ((Raw.ask q k,es),r) ∧ cached q es = none ∧ Plain q := by
  rcases w with ⟨⟨t,es⟩,r⟩
  cases t with
  | done => exact (h stop).elim
  | sign => exact (h zero).elim
  | ask q k =>
    unfold tickWith at h
    dsimp only at h
    rw [ask_view, proposed] at h
    cases hf : frame q with
    | some l => simp only [hf, Option.isSome_some, if_true] at h; exact (h zero).elim
    | none =>
      simp only [hf, Option.isSome_none, Bool.false_eq_true, if_false] at h
      by_cases pad : q = padding
      · rw [if_pos pad] at h
        exact (h six).elim
      rw [if_neg pad, cache_short o b es pad] at h
      cases hc : cached q es with
      | some z => simp only [hc, Option.isSome_some, if_true] at h; exact (h zero).elim
      | none =>
        refine ⟨q,k,es,r,rfl,hc,hf,pad,?_⟩
        intro form
        simp only [hc, Option.isSome_none, Bool.false_eq_true, if_false, seedBid, if_pos form] at h
        exact (h six).elim

def ticks (b : Bid) := b.rate.k

abbrev tick := s.tickWith d o b ticks

variable (p : Service sz (Empty × Coord)) (t : Raw sz Bool)
    (x : Empty × Coord → Label) (n : ℕ)

theorem follows (k : ℕ → ℕ)
    (eq : ∀ i < n, k i = s.tick d o b ((p.machine t).run x i)) :
    s.Follows p t x o k n := by
  constructor
  · rintro i hi q ⟨a,es,r,h,fresh⟩ plain
    rw [eq i hi, ReadLog.logAt, h]
    exact s.fresh_tick d o b ticks q a es r plain fresh
  · intro i hi
    by_cases small : k i ≤ 1
    · exact Or.inl small
    rw [eq i hi] at small
    obtain ⟨q,a,es,r,h,fresh,plain⟩ := s.expensive d o b ticks le_rfl le_rfl (Nat.zero_le _) _ small
    exact Or.inr ⟨q,⟨a,es,r,h,fresh⟩,plain⟩

end
end Uniform2754.Compiler.Tape.ReaderService.Route
