import Uniform2752LargeFirstReadExitCost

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

variable (a : Visits t c P N) (g : Bool)

/-- A declined near arrival can pay at lag ten, and also at lag nine
for a guard. This is separate from the ordinary block exit count. -/
def immediate (s d : ℕ) (guard : Bool) : ℚ :=
  if s = d+11 then 1 else if guard = true ∧ s = d+10 then 3 else 0

theorem immediate_nn (s d : ℕ) (guard : Bool) : 0 ≤ immediate s d guard := by
  unfold immediate
  split_ifs <;> norm_num

def declineCost : Visits t c P N → ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (fun n => immediate (b.loc a).start (b.date n) g))

theorem declineCost_nn (z : Visits t c P N) : 0 ≤ b.declineCost a g z := by
  rcases z with u|u|n
  · exact le_rfl
  · exact le_rfl
  exact immediate_nn _ _ _

theorem declineCost_sum [Fintype P] [Fintype N] :
    ∑ z, b.declineCost a g z = ∑ n, immediate (b.loc a).start (b.date n) g := by
  simp only [Visits,Fintype.sum_sum_type,declineCost,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add]

theorem immediate_pay [Fintype P] [Fintype N] (dest : target (Event.path k r) (b.loc a) g)
    (n : N) (lt : (b.loc (.inr (.inr n))).finish < (b.loc a).start) :
    increment (b.loc (.inr (.inr n))) (b.loc a) ≤ b.declineCost a g (.inr (.inr n)) := by
  by_cases zero : increment (b.loc (.inr (.inr n))) (b.loc a) = 0
  · rw [zero]
    exact b.declineCost_nn _ _ _
  have active := b.decline_pay a g dest n lt zero
  change Retained.Local.delta _ ((b.loc a).start-(b.date n+1)) _ ≤
    immediate (b.loc a).start (b.date n) g
  unfold Retained.Local.delta
  split
  · rcases active with time|⟨guard,time⟩
    · rw [show (b.loc a).start-(b.date n+1) = 10 by omega,immediate,if_pos time]
      norm_num
    rw [show (b.loc a).start-(b.date n+1) = 9 by omega,immediate,if_neg (by omega),
      if_pos ⟨guard,time⟩]
    norm_num
  exact immediate_nn _ _ _

#print axioms immediate_pay
#print axioms declineCost_sum
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
