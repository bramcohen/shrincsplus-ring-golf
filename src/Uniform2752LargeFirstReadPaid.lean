import Uniform2752LargeFirstReadCredit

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

variable [Fintype P] [Fintype N] [Subsingleton N] {n : ℕ}
    (e : Fin n ≃ Visits t c P N)
    (sorted : Monotone (fun z => priority (b.loc (e z))))
    (m : ℕ) (base : Visits t c P N → ℚ) (edge : Visits t c P N → Visits t c P N → ℚ)

def priceAt (a : Visits t c P N) (g : Bool) (d : ℕ) :=
  (Retained.Local.basicPrice (Event.width k) q (b.loc a).start - d + b.surcharge a g m) /
    Retained.Prefix.scale (b.loc a)

structure Paid : Prop where
  forced : ∀ a, (b.loc a).continued = true →
    1 / 2^((b.loc a).finish-(b.loc a).start) ≤ base a
  point : ∀ a, (b.loc a).continued = false →
    (b.loc a).start ≤ 44 ∧ ∃ g : Bool, (g = true → (b.loc a).start = 44) ∧
    target (Event.path k r) (b.loc a) g ∧ ∃ R,
      Deduction b.pick e D a R ∧ b.priceAt m a g R.card ≤ base a
  donor : ∀ a, (b.loc a).continued = false → ∀ i ∈ D, ∀ z, latest b.pick e i (.inl z) a →
    (leg (b.point z) (b.loc a)).delta / 2^((b.loc a).finish-(b.loc a).start) ≤ edge (.inl z) a

include h sorted in
theorem rates (adm : FirstCover.admissible k q m t) (live : D.Nonempty)
    (nn : ∀ z w, 0 ≤ edge z w) (paid : b.Paid D e m base edge) :
    Retained.Prefix.Rates b.loc b.pick base (fun d a => edge a d) e D (Event.width k) := by
  apply rates_of_deductions b.loc b.pick base edge e D _ paid.forced
  intro a fresh
  obtain ⟨i,hi⟩ := live
  obtain ⟨stop,g,hg,dest,R,ded,bound⟩ := paid.point a fresh
  have small : (b.loc a).src < 2049 := by
    rw [← (b.witness D h i hi a).1]
    exact Fin.isLt _
  refine ⟨small,R,b.credit a g,ded,b.credit_nn _ _,?_,?_⟩
  · exact b.cover_pair D h a g e sorted edge (fun y => nn y a) stop fresh dest (paid.donor a fresh)
  exact le_trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (b.credit_le D h a g i hi m adm hg)) (Retained.Prefix.scale_pos _).le) bound

#print axioms rates
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
