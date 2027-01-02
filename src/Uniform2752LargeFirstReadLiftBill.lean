import Uniform2752LargeFirstReadLift
import Uniform2752LargeFirstReadEmbed
import Uniform2752LargeSweepFlat

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {X : Type} (loc : X → Interval)

def eligible (u z : X) := (loc z).continued = false ∧
  (leg (loc u) (loc z)).delta ≠ 0

def excess (u z : X) :=
  if (loc z).continued then 0 else
    (leg (loc u) (loc z)).delta / 2^((loc z).finish-(loc z).start)

theorem excess_nn (u z : X) : 0 ≤ excess loc u z := by
  unfold excess
  split
  · exact le_rfl
  exact div_nonneg (Donor.Leg.nonneg _) (by positivity)

end Board

namespace Reads
variable {G F H B N I : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
  [Fintype G] [Fintype F] [Fintype H] [Fintype B] [Fintype N]
  [DecidableEq G] [DecidableEq F] [DecidableEq H] [DecidableEq B] [DecidableEq N] [Subsingleton N]
  (b : p.Reads k t r S c x I (Observations G F h) N)

open Board

theorem lift_raw {P Y : Type} [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]
    (b : p.Reads k t r S c x I P N) (i : Visits t c P N ↪ Y)
    (loc : Y → Interval) (pay : Y → ℚ) (A M : Finset P) (g : P → Bool) (D : Finset Y)
    {n : ℕ} (e : Fin n ≃ Visits t c P N) (m : ℕ)
    (nn : ∀ z, 0 ≤ pay z)
    (eq : ∀ z, loc (i z) = b.loc z)
    (le : ∀ z, b.rateAt e m M g z ≤ pay (i z))
    (tail : ∀ z ∈ A, i (.inl z) ∈ D) :
    b.bill e m M A g ≤ Donor.direct (Board.eligible loc) pay (Board.excess loc) D (univ.image i) := by
  unfold bill
  refine Donor.direct_embed i b.allowed (Board.eligible loc) (A.image Sum.inl) D
    (b.rateAt e m M g) (b.donor A) pay (Board.excess loc) (b.rate_nn e m M g)
    (b.donor_nn A) nn (Board.excess_nn loc) ?_ ?_ le ?_
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact tail z hz
  · intro u _ z edge
    rw [Board.eligible,eq,eq]
    exact edge
  · intro u hu z _
    rw [donor,if_pos hu,arc,Board.excess,eq,eq]

theorem lift_bill (a : G ↪ H) (f : F ↪ B)
    (loc : Board t c H B N h → Interval) (pay : Board t c H B N h → ℚ)
    {n : ℕ} (e : Fin n ≃ Board t c G F N h) (m : ℕ) (hide : G → Prop)
    (nn : ∀ z, 0 ≤ pay z)
    (eq : ∀ z, loc (lift a f z) = b.loc z)
    (le : ∀ z, b.rateAt e m (firstGroup G F h) isGuard z ≤ pay (lift a f z)) :
    b.bill e m (firstGroup G F h) (usable G F h hide) isGuard ≤
      Donor.cappedDirect (Board.eligible loc) pay (Board.excess loc) sinks (sources a f) := by
  rw [Donor.cappedDirect,if_pos (Board.separate a f),← image_lift]
  exact b.lift_raw (lift a f) loc pay _ _ _ _ e m nn eq le (Board.tail a f hide)

#print axioms lift_bill
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
