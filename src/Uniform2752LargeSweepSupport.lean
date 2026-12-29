import Uniform2752LargeSweepBalance
import Uniform2752LargeSweepLimits

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
attribute [local irreducible] Finset.univ

variable {q : ℕ}

theorem following_limit {c : Tests q} {a : Bucket q} {r : Ticket}
    (ok : sweepAllowed c a r) (b : Fin 11) :
    following c a r b ≤ if b.val = 0 then 15 else 12 := by
  unfold following
  split
  · exact Nat.le_of_lt_succ (lt_of_not_ge fun h => ok (.inr (.inl h)))
  · exact Nat.le_of_lt_succ (lt_of_not_ge fun h => ok (.inr (.inr (.inl ⟨_,h⟩))))

theorem incoming_limit {c : Tests q} {a : Bucket q} {r : Ticket}
    (ok : sweepAllowed c a r) (b : Fin 11) :
    incoming c a r b ≤ if b.val = 0 then 29 else if b.val = 1 then 15 else 12 := by
  unfold incoming
  by_cases hz : b.val = 0
  · rw [dif_pos hz,if_pos hz]
    exact Nat.le_of_lt_succ (lt_of_not_ge fun h => ok (.inl h))
  · rw [dif_neg hz,if_neg hz]
    have h := following_limit ok ⟨b.val - 1,by omega⟩
    simp only [show b.val - 1 = 0 ↔ b.val = 1 by omega] at h
    exact h

theorem arrivals_limit {c : Tests q} {a : Bucket q} {r : Ticket}
    (ok : sweepAllowed c a r) (b : Fin 11) : arrivals11 c a r b < 15 :=
  lt_of_not_ge fun h => ok (.inr (.inr (.inr ⟨b,h⟩)))

theorem physical_feasible (k : Fin 3) (a : Bucket q) (r : Ticket)
    (ok : sweepAllowed (MiddleBand.physical k q) a r) (b : Fin 11)
    (c h : Fin 30) (m : Fin 15)
    (hc : c.val = incoming (MiddleBand.physical k q) a r b)
    (hh : h.val = following (MiddleBand.physical k q) a r b)
    (hm : m.val = arrivals11 (MiddleBand.physical k q) a r b) :
    feasible b c h m := by
  refine ⟨hc.le.trans (incoming_limit ok b),hh.le.trans (following_limit ok b),?_,?_⟩
  · intro hb
    have eq : b = 0 := Fin.ext hb
    rw [hm,eq]
    simp only [arrivals11,MiddleBand.physical,block_zero,hits,notMem_empty,filter_false,card_empty]
  · rw [hc,hh,hm,count_balance]
    exact Nat.le_add_right _ _

#print axioms physical_feasible
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
