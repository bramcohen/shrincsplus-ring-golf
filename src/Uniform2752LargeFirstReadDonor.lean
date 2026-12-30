import Uniform2752LargeFirstReadPaid

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable (A : Finset P)

def arc (u a : Visits t c P N) : ℚ :=
  if (b.loc a).continued then 0 else
    (leg (b.loc u) (b.loc a)).delta / 2^((b.loc a).finish-(b.loc a).start)

theorem arc_nn (u a : Visits t c P N) : 0 ≤ b.arc u a := by
  unfold arc
  split
  · exact le_rfl
  exact div_nonneg (Donor.Leg.nonneg _) (by positivity)

def allowed (u a : Visits t c P N) := (b.loc a).continued = false ∧
  (leg (b.loc u) (b.loc a)).delta ≠ 0

def donor [DecidableEq P] [DecidableEq N] (u a : Visits t c P N) : ℚ :=
  if u ∈ A.image Sum.inl then b.arc u a else 0

theorem donor_nn [DecidableEq P] [DecidableEq N] (u a : Visits t c P N) : 0 ≤ b.donor A u a := by
  unfold donor
  split
  · exact b.arc_nn _ _
  exact le_rfl

theorem allowed_of_ne [DecidableEq P] [DecidableEq N] (u a : Visits t c P N) (ne : b.donor A u a ≠ 0) :
    u ∈ A.image Sum.inl ∧ b.allowed u a := by
  unfold donor at ne
  split at ne
  next mem =>
    refine ⟨mem,?_⟩
    unfold arc at ne
    split at ne
    · exact (ne rfl).elim
    next h => exact ⟨Bool.eq_false_iff.mpr h,fun zero => ne (by rw [zero,zero_div])⟩
  exact (ne rfl).elim

/-- A point excluded from the source pool is either terminal or
immediately overwritten by a run on the same label. -/
def closed (z : P) (i : I) :=
  (∀ a, (b.loc a).continued = false → b.obs z i = b.pick a i →
    (b.loc a).start ≤ (b.point z).finish) ∨
  ∃ y, (b.point z).finish = (b.loc y).start ∧ b.obs z i = b.pick y i ∧
    (b.loc y).continued = true ∧ (b.loc y).start < (b.loc y).finish

#print axioms allowed_of_ne
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
