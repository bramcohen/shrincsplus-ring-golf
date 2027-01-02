import HeavySiteRounded2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open Sieve.Columns.Fanout

structure Vectors (j : ℕ) where
  v : ℕ → List ℕ
  len : ∀ t < 36, (v t).length = 10
  early : ∀ t < j, ∀ i : Fin 8, (v t).getD (2+i.val) 0 = 0

def keep (j s f t : ℕ) := t ≤ j ∨ enabled (s/4) f t

namespace Vectors
variable {j : ℕ} (A : Vectors j) (f : ℕ)

def choose (t : ℕ) := if keep j s f t then A.v t else zero10

def select := (List.range 36).map (A.choose s f)

theorem take_eq (t : ℕ) :
    Uniform2752InteriorBandRates.take (A.select s f) 0 0 t =
      if t < 36 then A.choose s f t else zero10 := by
  by_cases h : t < 36
  · simp only [Uniform2752InteriorBandRates.take,if_neg (show ¬t > 35 by omega),
      Nat.not_lt_zero,false_and,if_false,if_pos h,select]
    exact lookup_range _ _ h
  simp [Uniform2752InteriorBandRates.take,h,show t > 35 by omega]

theorem lag_size (n : ℕ) : (lag (A.select s f) s 0 0 n).length = 10 := by
  have zero : zero10.length = 10 := by simp [zero10]
  unfold lag
  rw [A.take_eq]
  unfold choose
  split_ifs <;> first | exact zero | exact A.len _ (by omega)

theorem full : fullRows (rows s z (A.select s f) 0 0) := by
  intro i hi
  unfold rows
  cases i with
  | zero =>
    cases z
    · change zero10.length = 10
      simp [zero10]
    exact A.lag_size s f 9
  | succ i =>
    rw [incoming_at _ _ _ _ _ i (by omega)]
    exact A.lag_size s f _

theorem before (n : ℕ) (lo : 10 ≤ n) (hi : n < 14) (pre : s < n ∨ s < j+10) (i : Fin 8) :
    ((rows s z (A.select s f) 0 0).getD (n-9) []).getD (2+i.val) 0 = 0 := by
  unfold rows
  rw [incoming_lag _ _ _ _ _ _ (by split <;> omega) (by omega),lag,A.take_eq]
  unfold choose
  split_ifs <;> first | exact zero_marker i | exact A.early _ (by omega) i

theorem active {t : ℕ} (ht : t < 36) (yes : keep j s f t)
    (h : s-t ∈ lags z) :
    (rows s z (A.select s f) 0 0).getD (s-t-9) [] = A.v t := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp h
  have le : t ≤ s := by split at lo <;> omega
  unfold rows
  rw [incoming_lag _ _ _ _ _ _ lo hi,lag,if_neg (by omega),Nat.sub_sub_self le,
    A.take_eq,if_pos ht,choose,if_pos yes]
end Vectors
end Ledger

#print axioms Ledger.Vectors.take_eq
#print axioms Ledger.Vectors.lag_size
#print axioms Ledger.Vectors.full
#print axioms Ledger.Vectors.before
#print axioms Ledger.Vectors.active
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
