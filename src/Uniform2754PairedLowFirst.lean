import Uniform2754PairedLow
import Uniform2754PairedHighFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

def Covers (k : Fin 3) (q : ℕ) (xs : List ℕ) : Prop :=
  ∀ n, n ≤ q →
    Tape.charge registered (Event.width k) 0 (PairedHigh.after k q) false false 0 n 0 0 0 0 ≤ xs.getD n 0

theorem initialLe {u q D : ℕ} {A : _root_.Alias29.PairLite.Cells} {B : Tape.Rates} {xs : List ℕ}
    (hu : 1 < u) (hD : 0 < D) (h : ∀ n, n ≤ q →
      Tape.charge A u 0 B false false 0 n 0 0 0 0 ≤ xs.getD n 0) :
    Tape.start u q false (Tape.step A u 0 q D B) ≤ PairedHigh.initial u q xs := by
  simp only [Tape.start,PairedHigh.initial,seriesAcc]
  apply sum_le_sum
  intro n hn
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  simp only [Tape.guarded,Tape.flag,Tape.step,Bool.false_eq_true,if_false,if_true,
    Tape.firstPrice _ _ _ _ _ _ _ hu hD]
  exact h n (Nat.lt_succ_iff.mp (mem_range.mp hn))

theorem viaFirst {k : Fin 3} {q a : ℕ} {xs : List ℕ} (h : Covers k q xs)
    (bound : PairedHigh.initial (Event.width k) q xs ≤ a * (Event.width k)^q) :
    LowRow.Upper k q a := by
  have hu : 1 < Event.width k := by
    have v := widthOK k
    rcases v with v|v|v <;> omega
  have hD : 0 < JoinedPrices.burst q := by unfold JoinedPrices.burst; omega
  apply LowRow.byTape k (JoinedPrices.burst q)
  rw [Tape.result,peel _ _ _ _ 0 (by decide)]
  exact (initialLe hu hD h).trans bound

theorem unchanged : ∀ (k : Fin 3) (i : Fin 28), ¬ LowRow.Needs k (i.val+1) →
    direct k.val (i.val+1) = Capped.proposed k.val (i.val+1) := by decide +kernel

theorem extend (h : ∀ (k : Fin 3) (i : Fin 28), LowRow.Needs k (i.val+1) →
    LowRow.Upper k (i.val+1) (direct k.val (i.val+1))) : LowRow.Certified direct := by
  intro k i
  by_cases b : LowRow.Needs k (i.val+1)
  · exact h k i b
  rw [unchanged k i b]
  exact LowRow.existing k _ (by omega) b

theorem replace {p : LowRow.Table} (base : LowRow.Certified direct)
    (h : ∀ (k : Fin 3) (i : Fin 28), p k.val (i.val+1) ≠ direct k.val (i.val+1) →
      LowRow.Upper k (i.val+1) (p k.val (i.val+1))) : LowRow.Certified p := by
  intro k i
  by_cases b : p k.val (i.val+1) = direct k.val (i.val+1)
  · rw [b];exact base k i
  exact h k i b
#print axioms viaFirst
#print axioms extend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
