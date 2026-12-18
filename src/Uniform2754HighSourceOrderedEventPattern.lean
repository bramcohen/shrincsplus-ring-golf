import Uniform2754HighSourceOrderedEventFinal
/-!
`patIndep` (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.

A `Ticket` is `Route × Ranks`.  `Event.path` / `Event.turn` read the route `y.1`; `Event.digits` reads the ranks `y.2`.  So the win pattern `patOf x t0 y` is a function of `y.2` alone, and for an event `Hi` that depends on the route only
(`hHi`: the entry state of a helper is a site / direction statement), the pattern is independent of `Hi` with one global law `patLaw`.

* `prob_prod` : the uniform law on `α × β` is the product law.
* `prob_coords` : events depending on different coordinates are independent.
* `hw_of_route` : `P(W_pat) = patLaw pat * P(Hi)` when `W_pat ↔ Hi ∧ patOf = pat` (the `hw` input of `eventBlockDominance`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

theorem prob_prod {α β : Type} [Fintype α] [Fintype β] (P : α → Prop) (Q : β → Prop) :
    probability (fun y : α × β => P y.1 ∧ Q y.2) = probability P * probability Q := by
  classical
  unfold probability avg
  have e : ∀ y : α × β, Masks.ind (P y.1 ∧ Q y.2) = Masks.ind (P y.1) * Masks.ind (Q y.2) := by
    intro y
    unfold Masks.ind
    by_cases h1 : P y.1 <;> by_cases h2 : Q y.2 <;> simp [h1, h2]
  simp only [e, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]

theorem prob_true {β : Type} [Fintype β] (b0 : β) : probability (fun _ : β => True) = 1 := by
  classical
  unfold probability avg
  have hc : (Fintype.card β : ℚ) ≠ 0 := by
    have : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨b0⟩
    exact_mod_cast this.ne'
  simp [Masks.ind, hc]

theorem prob_coords {α β : Type} [Fintype α] [Fintype β] (y0 : α × β) (P Q : α × β → Prop)
    (hP : ∀ y y', y.1 = y'.1 → (P y ↔ P y')) (hQ : ∀ y y', y.2 = y'.2 → (Q y ↔ Q y')) :
    probability (fun y => P y ∧ Q y) = probability P * probability Q := by
  obtain ⟨PR, hPR⟩ : ∃ PR : α → Prop, ∀ y, P y ↔ PR y.1 :=
    ⟨fun a => ∃ y, y.1 = a ∧ P y, fun y => ⟨fun h => ⟨y, rfl, h⟩, fun ⟨y', e, h⟩ => (hP y' y e).mp h⟩⟩
  obtain ⟨QR, hQR⟩ : ∃ QR : β → Prop, ∀ y, Q y ↔ QR y.2 :=
    ⟨fun b => ∃ y, y.2 = b ∧ Q y, fun y => ⟨fun h => ⟨y, rfl, h⟩, fun ⟨y', e, h⟩ => (hQ y' y e).mp h⟩⟩
  have h1 : probability P = probability PR := by
    have := prob_prod (β := β) PR (fun _ => True)
    rw [prob_true y0.2, mul_one] at this
    rw [← this]
    exact prob_congr fun y => by simp [hPR y]
  have h2 : probability Q = probability QR := by
    have := prob_prod (α := α) (fun _ => True) QR
    rw [prob_true y0.1, one_mul] at this
    rw [← this]
    exact prob_congr fun y => by simp [hQR y]
  rw [h1, h2, ← prob_prod PR QR]
  exact prob_congr fun y => by rw [hPR y, hQR y]

variable (x : Ticket) (t0 : ℕ)

/-- The win pattern of `y` over the block that starts at `t0`. -/
def patOf (y : Ticket) : Pat := fun d => decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val))

/-- The global law of the win pattern. -/
def patLaw (pat : Pat) : ℚ := probability (fun y : Ticket => patOf x t0 y = pat)

theorem patLaw_nonneg (pat : Pat) : 0 ≤ patLaw x t0 pat := probNN _

theorem patOf_ranks (y y' : Ticket) (h : y.2 = y'.2) : patOf x t0 y = patOf x t0 y' := by
  have : Event.digits y = Event.digits y' := by
    unfold Event.digits
    rw [h]
  funext d
  simp only [patOf, this]

/-- **`patIndep`.**  For a route-only event `Hi`, the pattern is independent of `Hi` with the global law. -/
theorem hw_of_route (Hi : Ticket → Prop) (hHi : ∀ y y' : Ticket, y.1 = y'.1 → (Hi y ↔ Hi y'))
    (W : Ticket → Prop) (pat : Pat) (hW : ∀ y, W y ↔ Hi y ∧ patOf x t0 y = pat) :
    probability W = patLaw x t0 pat * probability Hi := by
  have y0 : Ticket := ((⟨0, by norm_num⟩, ⟨0, by norm_num⟩), ⟨0, by norm_num⟩)
  have h := prob_coords y0 Hi (fun y => patOf x t0 y = pat) hHi
    (fun y y' e => by rw [patOf_ranks x t0 y y' e])
  rw [prob_congr hW, h, mul_comm]
  rfl

#print axioms prob_coords
#print axioms hw_of_route
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
