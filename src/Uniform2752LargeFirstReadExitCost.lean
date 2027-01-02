import Uniform2752LargeFirstReadNeighbor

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

include h in
theorem out_price (i : I) (hi : i ∈ D) (e : ℕ) (adm : FirstCover.admissible k q e t)
    (hg : g = true → (b.loc a).start = 44) :
    ∑ y, exitCost b.loc b.out a g y ≤
      (Retained.Local.exitPrice (Event.width k) e (b.loc a).start g : ℚ) := by
  exact exitCost_le b.loc b.out a g _ _ ((b.span D h a).1.trans (b.span D h a).2)
    hg b.out_pos (b.out_limit D h e i hi adm)

include h in
theorem out_pay (i : I) (hi : i ∈ D) (dest : target (Event.path k r) (b.loc a) g)
    (y : Visits t c P N) (out : b.out y) (lt : (b.loc y).finish < (b.loc a).start) :
    increment (b.loc y) (b.loc a) ≤ exitCost b.loc b.out a g y := by
  by_cases zero : increment (b.loc y) (b.loc a) = 0
  · rw [zero]
    exact exitCost_nn _ _ _ _ _
  have active := active_neighbor _ _ _ _ (b.out_close D h i hi y out) dest
    (b.out_pos y out) lt zero
  exact le_of_eq (if_pos (show y ∈ activeSources b.loc b.out a g from
    mem_filter.mpr ⟨mem_univ _,out,active⟩)).symm

theorem decline_pay (dest : target (Event.path k r) (b.loc a) g)
    (n : N) (lt : (b.loc (.inr (.inr n))).finish < (b.loc a).start)
    (nz : increment (b.loc (.inr (.inr n))) (b.loc a) ≠ 0) :
    Retained.Local.activeExit (b.loc a).start (b.date n) g := by
  have near : Rank.adjacent (Event.path k r) (b.date n+1)
      (Rank.decline (Event.path k r) (b.date n)).dst := by
    rw [Rank.decline_site]
    unfold Rank.adjacent
    split <;> omega
  exact active_neighbor (Event.path k r) (b.loc (.inr (.inr n))) (b.loc a) g near dest (Nat.succ_pos _) lt nz

#print axioms out_price
#print axioms out_pay
#print axioms decline_pay
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
