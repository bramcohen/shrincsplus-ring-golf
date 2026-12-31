import Uniform2752MarkedCenters

/-!
# Remove the permanent limits on the middle band

A row supplier proves the scheduled cost on allowed draws and the
single-ticket estimates for its tests. This gives the unrestricted
weighted inequality with exactly one additional middle spill.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
namespace MiddleBand

structure Tests (q : ℕ) where
  first : Ticket → Fin q → Finset Ticket
  second : Ticket → Fin q → Finset Ticket
  center : Ticket → Fin 10 → Fin q → Finset Ticket
  edge : Ticket → Fin 11 → Fin q → Finset Ticket
  resolve : Ticket → Fin 10 → Fin q → Finset Ticket

variable {q : ℕ}

def allowed (c : Tests q) (a : Bucket q) (r : Ticket) : Prop :=
  ¬ (34 ≤ (hits (c.first r) a).card ∨ 19 ≤ (hits (c.second r) a).card ∨
    (∃ b, 13 ≤ (hits (c.center r b) a).card) ∨ ∃ b, 15 ≤ (hits (c.edge r b) a).card)

def outside (k : Fin 3) (c : Tests q) (a : Bucket q) (r : Ticket) : Prop :=
  ¬ allowed c a r ∧ ∃ j ∈ Ico 26 36, deepAt j k q a r

def width (k : Fin 3) : ℚ := 16 * 2^k.val

def charge (k : Fin 3) (q : ℕ) : ℚ :=
  let u := width k
  (q.choose 34 : ℚ) / u^34 + (q.choose 19 : ℚ) / (16*u)^19 +
    (q : ℚ) / 512 * (10 * q.choose 13 / (2048 : ℚ)^13) +
    11 * q.choose 15 / (1024 : ℚ)^15

structure Counts (k : Fin 3) (c : Tests q) : Prop where
  first : ∀ r l, ((c.first r l).card : ℚ) ≤ Fintype.card Ticket * (1 / width k)
  second : ∀ r l, ((c.second r l).card : ℚ) ≤ Fintype.card Ticket * (1 / (16 * width k))
  center : ∀ r b l, ((c.center r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048)
  edge : ∀ r b l, ((c.edge r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024)
  resolve : ∀ r b l, ((c.resolve r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 512)
  both : ∀ r b l, ((c.center r b l ∩ c.resolve r b l).card : ℚ) ≤
    Fintype.card Ticket * (1 / 2048 * (1 / 512))
  necessary : ∀ a r, outside k c a r → ∀ b, ∃ l, a l ∈ c.resolve r b l

theorem exceptional {k : Fin 3} {c : Tests q} (h : Counts k c) :
    prob q (outside k c) ≤ charge k q := by
  refine marked_ticket_spill (width k) q (outside k c) c.first c.second c.center c.edge
    h.first h.second ?_ h.edge ?_
  · intro r b
    exact center_price (fun a => outside k c a r) (c.center r b) (c.resolve r b)
      (h.center r b) (h.resolve r b) (h.both r b) (fun a ha => h.necessary a r ha b)
  · intro a r ha
    exact not_not.mp ha.1

theorem unrestricted {k : Fin 3} {c : Tests q} (h : Counts k c)
    {w t : ℚ} (hw : 0 ≤ w)
    (scheduled : w * (∑ j ∈ Ico 26 36, prob q (fun a r => deepAt j k q a r ∧ allowed c a r)) ≤ t) :
    w * (∑ j ∈ Ico 26 36, prob q (deepAt j k q)) ≤ t + w * charge k q := by
  rw [deep_band_split k q (Ico 26 36) (allowed c), mul_add]
  exact add_le_add scheduled (mul_le_mul_of_nonneg_left (exceptional h) hw)

end MiddleBand
end
end Short2755.Primary.RootGame.Alias29.Reentry
