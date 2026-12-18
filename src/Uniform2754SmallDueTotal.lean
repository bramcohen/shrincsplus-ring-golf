import Uniform2754SmallDueCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {g : Fin q → Status} {w : Window} {p : Pick (Fin q)}

def billEnd (u c : ℕ) (n : Bool → ℕ) (d : Fin 4) (i first : Bool) (V : Mask → EndQuote) :=
  ∑ m ∈ selected d i first,endTicket u c n (Partial.due i d m) m (V m)

theorem totalEnd {C : RowCost (Fin q)} {d : Fin 4} {i first : Bool} {V : Mask → EndQuote}
    (h : FullFits 7 g w) (hp : weight g u 7 p ≠ 0)
    (nn : ∀ m ∈ selected d i first, ∀ a s, 0 ≤ V m a s)
    (pay : ∀ m ∈ selected d i first,CoversEnd u k C g p (Partial.due i d m) m (V m)) :
    terminalPanel u k d C i first g p ≤ billEnd u w.k (load p) d i first V := by
  let A (x : Bits 4) (m : Mask) := orientedEnd g u (Partial.due i d m) m p (V m) x
  refine le_trans (b:=avg fun x => ∑ m ∈ selected d i first,A x m) ?_ ?_
  · apply avgMono
    intro x
    apply max_le
    · exact sum_nonneg fun m hm => (le_max_left ..).trans (majorize x (nn m hm) (pay m hm))
    exact sum_le_sum fun m hm => (le_max_right ..).trans (majorize x (nn m hm) (pay m hm))
  apply le_of_eq
  unfold billEnd
  simp_rw [←endTicketEq h hp]
  unfold avg
  rw [sum_comm,sum_div]
#print axioms totalEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
