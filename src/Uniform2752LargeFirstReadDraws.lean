import Uniform2752LargeFirstReadGroupCard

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

variable [DecidableEq P] [DecidableEq N] {n : ℕ} (e : Fin n ≃ Visits t c P N)

variable (z : Fin 11)

local notation "enterAt" => (fromEntry (t := t) (c := c) (P := P) (N := N) z)
local notation "extraAt" => (fromExtra (t := t) (c := c) (P := P) (N := N) z)

variable (sorted : Monotone (fun a => priority (b.loc (e a))))
include sorted

def excluded (a : Extras t c) :=
  (beforeSet (number e) (groupAt t c P N a.1)
    (fromExtra (t := t) (c := c) (P := P) (N := N) a.1 a.2)).card

theorem draw_product (m : ℕ) :
    (∏ a : Fin ((t.arrivals z).val - must (compulsory c z)),
      ((m - excluded e ⟨z,a⟩ : ℕ) : ℚ)) =
      ((m-(t.state z.castSucc).1.val).descFactorial
        ((t.arrivals z).val - must (compulsory c z)) : ℚ) := by
  have inj : Function.Injective (number e ∘ extraAt) :=
    (number_injective e).comp (extra_inj z)
  have prod := before_fall (number e ∘ extraAt) univ m (t.state z.castSucc).1.val inj.injOn
  rw [card_univ,Fintype.card_fin] at prod
  refine Eq.trans (prod_congr rfl ?_) prod
  intro a _
  change ((m - (beforeSet (number e) (groupAt t c P N z) (extraAt a)).card : ℕ) : ℚ) = _
  rw [b.deduction_card e z sorted a,Nat.sub_add_eq]

theorem ordered_product (law : Law) :
    (∏ a : Fin ((t.arrivals z).val - must (compulsory c z)),
      ((law.price (t.state z.castSucc).2 - excluded e ⟨z,a⟩ : ℕ) : ℚ) / 4096) =
      Rank.orderedPrice law (compulsory c z) (t.state z.castSucc) (t.arrivals z) := by
  rw [prod_div_distrib,b.draw_product e z sorted,prod_const,card_univ,Fintype.card_fin]
  rfl

#print axioms ordered_product
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
