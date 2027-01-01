import Uniform2752InteriorJointSliceImage
import Uniform2752InteriorJointCompulsorySplit
import Uniform2752InteriorJointOrderAverage

/-! JointRecordEncoder2752. Outer fiber key, dependent occurrence space `Ω v`,
encoder `enc`, and first-injection `recover` giving fiber multiplicity `≤ 1` for `6.2.2.10`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

variable {k : Fin 3} {q : ℕ}

/-- An outer-fiber record encoder for a fixed accepted column tuple `t`,
carrying a finite outer fiber key `B`, a dependent occurrence space `Ω : B → Type`,
an encoder `enc`, and the first-injection recovery property (`recover`) ensuring
per-draw fiber multiplicity `≤ 1`. -/
structure FiberEncoder (k : Fin 3) {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (menu : Finset Arc → ℕ) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2) where
  B : Type
  [finB : Fintype B]
  Ω : B → Type
  [finΩ : ∀ v, Fintype (Ω v)]
  enc : Bucket q → Ticket → (RosterFor q u z.2 × TermIndex q) → Σ v, Ω v
  recover : ∀ a r i j,
    termPiece k lo hi menu c u z t a r i ≠ 0 →
    termPiece k lo hi menu c u z t a r j ≠ 0 →
    enc a r i = enc a r j →
      i.2 = j.2 ∧ ∀ v, i.1 (.inr v) = j.1 (.inr v)

attribute [instance] FiberEncoder.finB FiberEncoder.finΩ

namespace FiberEncoder
variable {lo : 4 ≤ q} {hi : q ≤ 28} {menu : Finset Arc → ℕ}
  {c : Case} {u : Trace11} {z : Finset (Fin q) × Offsets}
  {t : Columns (finalState u).2.2.1.val z.2}
  (E : FiberEncoder k lo hi menu c u z t)

local notation "S" => fromTickets k q lo hi menu
local notation "piece" => termPiece k lo hi menu c u z t

/-- First-injection support: on any draw `(a, r)` where `groupDraw E.enc piece x a r ≠ 0`,
there is a unique active index `i` with `E.enc a r i = x` and `groupDraw = piece`
(multiplicity `≤ 1`). -/
theorem support (x : Σ v, E.Ω v) (a : Bucket q) (r : Ticket)
    (nz : groupDraw E.enc piece x a r ≠ 0) :
    ∃ i, E.enc a r i = x ∧ piece a r i ≠ 0 ∧ groupDraw E.enc piece x a r = piece a r i :=
  recordSupport k lo hi menu c u z t E.enc E.recover x a r nz

/-- Draws with initial center set different from `z.1` have zero grouped weight. -/
theorem initialOff (x : Σ v, E.Ω v) (a : Bucket q) (r : Ticket)
    (off : centersAt k a r 0 ≠ z.1) :
    groupDraw E.enc piece x a r = 0 := by
  by_contra nz
  obtain ⟨i, _, hi, _⟩ := E.support x a r nz
  have zero : forcedDraw S c u z t i.1 a r = 0 := forcedInitial S c u z t i.1 a r off
  exact hi (by simp [termPiece, zero])

/-- Slice-sum reduction: bounding each outer fiber's inner sum by `cost v`
bounds the full roster sum `∑ f, startMean k z.1 (forcedDraw S c u z t f)`. -/
theorem sum_le (cost : E.B → ℚ)
    (pay : ∀ v, (∑ x : E.Ω v, startMean k z.1 (groupDraw E.enc piece ⟨v, x⟩)) ≤ cost v) :
    (∑ f, startMean k z.1 (forcedDraw S c u z t f)) ≤ ∑ v, cost v :=
  sliceImage k lo hi menu c u z t E.enc cost pay

end FiberEncoder

/-- Block-level dated extra-arrival order average: wraps `orderAverage` to convert
per-day `orderMass` products into a single uniform `1 / m!` order average. -/
theorem blockExtraOrderAverage {A : Type} [Fintype A] [DecidableEq A]
    (E : Fin 4 → Finset A) {n m : ℕ}
    (bound : ∀ i, (E i).card ≤ n)
    (size : Fintype.card (Bands.Arrival.DatedOrders.Tagged E) = m)
    (H : (Fin 4 → InjTuple n A) → ℚ)
    (F : (Fin m ≃ Bands.Arrival.DatedOrders.Tagged E) → ℚ)
    (same : ∀ d : Fin m → Fin 4, ∀ h : Bands.Arrival.DatedOrders.correct d
      (Bands.Arrival.DatedOrders.dateOf E), ∀ p,
      F (Bands.Arrival.DatedOrders.assembleBy (Bands.Arrival.DatedOrders.stable E d h p)) =
        H (fun i => Bands.Arrival.DatedOrders.listTuple (E i) (bound i) (p i))) :
    (∑ x, (∏ i, Bands.Arrival.DatedOrders.orderMass (E i) (x i)) * H x) =
      (∑ e, F e) / (m.factorial : ℚ) :=
  Bands.Arrival.DatedOrders.orderAverage E bound size H F same

#print axioms FiberEncoder.support
#print axioms FiberEncoder.initialOff
#print axioms FiberEncoder.sum_le
#print axioms blockExtraOrderAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
