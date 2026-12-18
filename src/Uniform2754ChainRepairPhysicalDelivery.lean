import Uniform2754ChainRepairPhysicalTerminal
import Uniform2754ChainRepairPhysicalMotion
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {D : Finset Seed} {c : Account}

theorem deliver (h : c.valid w 36 D) (g : Status) (plain : g=.pending ∨ g=.centered)
    (start : ∀ x∈D,(play x).site 36=w.site 36 ↔ g.live=true)
    (key : g.live=c.hot) :
    ∃ W, Flex.Input play w D g W ∧ W (!g.live) ≤ c.fee true := by
  cases c with
  | ordinary C =>
    have m : C.holds w 36 D := by cases C <;> first | exact h | contradiction
    exact Credit.deliver m g plain start key
  | marked u M =>
    obtain ⟨lo,q⟩ := h
    rcases plain with rfl|rfl
    · have k := q.input lo (fun x j e => Bool.false_ne_true ((start x j).mp e))
      exact ⟨_,k,le_rfl⟩
    contradiction


theorem unused (h : c.valid w 36 D)
    (unpaid : c=.ordinary .fresh → (D.card:ℚ)≤2^46) : (D.card:ℚ) ≤ c.fee false := by
  cases c with
  | ordinary C =>
    have m : C.holds w 36 D := by cases C <;> first | exact h | contradiction
    exact Credit.unused m (fun e => unpaid (by rw [e]))
  | marked u M =>
    obtain ⟨_,q⟩ := h
    exact q.endCost

theorem low (h : c.valid w 36 D) (b : Bool) : 0 ≤ c.fee b := by
  cases c with
  | ordinary C =>
    have m : C.holds w 36 D := by cases C <;> first | exact h | contradiction
    exact Credit.low m b
  | marked u M =>
    obtain ⟨lo,q⟩ := h
    cases b
    · exact (Nat.cast_nonneg _).trans q.endCost
    exact q.nn lo

#print axioms deliver
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

