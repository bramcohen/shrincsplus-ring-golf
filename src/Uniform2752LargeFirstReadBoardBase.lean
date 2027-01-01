import Uniform2752LargeFirstReadLiftBill
import Uniform2752LargeFirstReadRowRank

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board
variable {H B N : Type} {t : Timeline} {c : Change} {h : ℕ}
    (k : Fin 3) (q m : ℕ) [Fintype N] (date : N → ℕ)
    (loc : Board t c H B N h → Interval)
    (rank : H → ℕ) (run : Extras t c → ℕ)

def basic (v : Interval) (guard : Bool) (d : ℕ) : ℚ :=
  (Retained.Local.basicPrice (Event.width k) q v.start - (d : ℚ) +
    ((Retained.Local.exitPrice (Event.width k) m v.start guard : ℚ) +
      ∑ n, Reads.immediate v.start (date n) guard)) / Retained.Prefix.scale v

def deduction : Observations H B h → ℕ :=
  Sum.elim rank (fun _ => 0)

def base (a : Board t c H B N h) : ℚ :=
  if (loc a).continued then 1 / 2^((loc a).finish-(loc a).start)
  else max 0 (match a with
    | .inl z => basic k q m date (loc a) (isGuard z) (deduction rank z)
    | .inr (.inl (.inr (.inl u))) => basic k q m date (loc a) false (run u)
    | _ => 0)

theorem base_nn (a) : 0 ≤ base k q m date loc rank run a := by
  unfold base
  split
  · positivity
  exact le_max_left _ _

end Board

namespace Reads
open Board

variable {G F H B N I : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
  [Fintype G] [Fintype F] [Fintype N]
  [DecidableEq G] [DecidableEq F] [DecidableEq N]
  (b : p.Reads k t r S c x I (Observations G F h) N)

theorem rate_lift (a : G ↪ H) (f : F ↪ B) (m : ℕ)
    (loc : Board t c H B N h → Interval) (rank : H → ℕ)
    (eq : ∀ z, loc (lift a f z) = b.loc z)
    (key : ∀ z, rank (a z) = firstRank (fun y => b.point (.inl y)) z)
    (z : Board t c G F N h) :
    b.rateAt b.rowNumber m (firstGroup G F h) isGuard z =
      Board.base k q m b.date loc rank (runRank t c (p.runPoint k t r c x)) (lift a f z) := by
  have ded (v : Observations G F h) :
      (reserved b.rowNumber (firstGroup G F h) v).card =
        deduction rank (Sum.map a (Sum.map f id) v) := by
    rcases v with g|v
    · exact (b.reserved_first _ (fun _ => rfl) g).trans (key g).symm
    · rw [reserved,if_neg (by simp [firstGroup])]
      rfl
  unfold rateAt Board.base
  simp only [eq]
  by_cases hc : (b.loc z).continued = true
  · simp only [hc,if_true]
  rw [if_neg hc,if_neg hc]
  rcases z with z|((u|v|w)|n)
  · simp only [priceAt,surcharge,ded]
    rcases z with z|z|z <;> rfl
  · rfl
  · simp only [b.excluded_run,priceAt,surcharge]
    rfl
  · rfl
  · rfl

#print axioms rate_lift
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
