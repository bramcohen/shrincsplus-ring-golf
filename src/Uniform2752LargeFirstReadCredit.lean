import Uniform2752LargeFirstReadImmediate
import Uniform2752LargeFirstReadLatest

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

variable [Fintype P] [Fintype N] (a : Visits t c P N) (g : Bool)

def credit (y : Visits t c P N) :=
  exitCost b.loc b.out a g y + b.declineCost a g y

theorem credit_nn (y : Visits t c P N) : 0 ≤ b.credit a g y :=
  add_nonneg (exitCost_nn _ _ _ _ _) (b.declineCost_nn _ _ _)

def surcharge (m : ℕ) : ℚ :=
  (Retained.Local.exitPrice (Event.width k) m (b.loc a).start g : ℚ) +
    ∑ n, immediate (b.loc a).start (b.date n) g

include h in
theorem credit_le (i : I) (hi : i ∈ D) (m : ℕ) (adm : FirstCover.admissible k q m t)
    (hg : g = true → (b.loc a).start = 44) :
    ∑ y, b.credit a g y ≤ b.surcharge a g m := by
  unfold credit surcharge
  rw [sum_add_distrib,b.declineCost_sum]
  exact add_le_add (b.out_price D h a g i hi m adm hg) le_rfl

variable [Subsingleton N] {n : ℕ} (e : Fin n ≃ Visits t c P N)
    (sorted : Monotone (fun z => priority (b.loc (e z))))

include h sorted in
theorem cover_pair (edge : Visits t c P N → Visits t c P N → ℚ)
    (nn : ∀ y, 0 ≤ edge y a)
    (stop : (b.loc a).start ≤ 44) (fresh : (b.loc a).continued = false)
    (dest : target (Event.path k r) (b.loc a) g)
    (points : ∀ i ∈ D, ∀ z, latest b.pick e i (.inl z) a →
      (leg (b.point z) (b.loc a)).delta / 2^((b.loc a).finish-(b.loc a).start) ≤ edge (.inl z) a)
    (i : I) (hi : i ∈ D) (y : Visits t c P N) (last : latest b.pick e i y a) :
    increment (b.loc y) (b.loc a) ≤ b.credit a g y + edge y a * Retained.Prefix.scale (b.loc a) := by
  have lt := b.prior_gap D h e sorted i hi y a last.1 last.2.1 fresh
  rcases y with z|u|n
  · rw [leg_rate _ _ lt]
    exact le_add_of_nonneg_of_le (b.credit_nn _ _ _) (mul_le_mul_of_nonneg_right
      (points i hi z last) (Retained.Prefix.scale_pos _).le)
  · have out := b.latest_exit D h e sorted i hi u a last fresh stop
    exact le_add_of_le_of_nonneg ((b.out_pay D h a g i hi dest _ out lt).trans
      (le_add_of_nonneg_right (b.declineCost_nn _ _ _)))
      (mul_nonneg (nn _) (Retained.Prefix.scale_pos _).le)
  exact le_add_of_le_of_nonneg ((b.immediate_pay a g dest n lt).trans
    (le_add_of_nonneg_left (exitCost_nn _ _ _ _ _))) (mul_nonneg (nn _) (Retained.Prefix.scale_pos _).le)

#print axioms credit_le
#print axioms cover_pair
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
