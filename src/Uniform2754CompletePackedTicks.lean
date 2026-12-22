import Mathlib.Algebra.BigOperators.Fin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
open Finset
set_option maxHeartbeats 3000000

/-- One integer per date, with 24 fields. Each field reserves its low
bit for the route and carries a 31-bit retained tick allowance. -/
structure Schedule where
  dates : List ℕ
  reserve : ℕ

namespace Schedule

def field (S : Schedule) (j k m : ℕ) :=
  ((S.dates[j]?.getD 0) >>> (32*(8*k+m))) % 4294967296

def ticks (S : Schedule) (j : Fin 44) (k : Fin 3) (m : Fin 8) :=
  S.field j.val k.val m.val / 2

def ordered (S : Schedule) (j : Fin 44) (k : Fin 3) (m : Fin 8) :=
  S.field j.val k.val m.val % 2 = 1

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) :
    tally f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,Fin.sum_univ_castSucc]
    rfl

def total (S : Schedule) :=
  tally (fun j => tally (fun k => tally (fun m => S.field j k m / 2) 8) 3) 44 + S.reserve

theorem total_eq (S : Schedule) :
    S.total = (∑ j, ∑ k, ∑ m, S.ticks j k m) + S.reserve := by
  simp only [total,tally_eq,ticks]

#print axioms total_eq
end Schedule
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
