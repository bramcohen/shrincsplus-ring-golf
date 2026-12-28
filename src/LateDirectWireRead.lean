import LateDirectWire
import LateDirectJumpRead
import LateDirectChain

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
open Numeric Numeric.Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def sheet (D : Bank.Run.Frame) (K : Bank.Run.Directory) (n b : ℕ) : SparseBound where
  fine i a w := D.access K n b i a (Twin.pack w)
  pool := D.pooled n

def tape (T : Bank.Run.Tape) (n : ℕ) : Tape where
  marker := T.marker
  slots b := sheet (T.slots b) T.directory n b
  bill b := Twin.page (T.bill b)

theorem lift_eq (n b a : ℕ) (w : Window) :
    Bank.Run.lift n b a (Twin.pack w) = Twin.pack (lifted n b a w) := by
  have distribute (p : Prop) [Decidable p] (x y : Window) :
      Twin.pack (if p then x else y) = if p then Twin.pack x else Twin.pack y := by
    by_cases h : p
    · simp only [if_pos h]
    simp only [if_neg h]
  rw [lifted,distribute]
  rfl

theorem fill_eq (D : Bank.Run.Frame) (K : Bank.Run.Directory) (n b : ℕ) (X : Bank.Run.Values) :
    Twin.page (Bank.Run.fill D K n b X) =
      pull n b ((sheet D K n b).fill (Twin.page X)) := by
  simp only [Twin.page,Bank.Run.fill,lift_eq,pull,SparseBound.fill,sheet]

theorem full_eq (T : Bank.Run.Tape) (n b : ℕ) :
    Twin.page (T.full n b) = (tape T n).full n b := by
  rw [Bank.Run.Tape.full,fill_eq]
  rfl

variable {u b n C : ℕ} {Q : Page} {I X : Bank.Run.Values} {P : Bank.Run.Prices}

theorem short_under (T : Bank.Run.Tape) (P : Bank.Run.Prices) (hu : Width u) (n : ℕ)
    (hb : b ≠ 0) :
    Covered (T.bound u n b) ((tape T n).short (Twin.prices P) u n b)
      (Twin.page (T.short P u n b)) := by
  have h := Twin.guarded P (Tape.width hu b) hb n T.marker (T.bill b) (T.full n (b+1))
  rw [full_eq] at h
  rw [Bank.Run.Tape.short,fill_eq]
  exact pull_under (fill_under h (sheet (T.slots b) T.directory n b)) n b

theorem fine_ok (hu : Width u) (hb : b ≠ 0) (cov : Covered C Q (Twin.page X))
    (i : Bool) (a : ℕ) (w : Bank.Run.State) (v : ℕ)
    (h : Bank.Run.test P u b n C I X i a w v = true) :
    Tags.test (Twin.prices P) u b n C (Twin.page I) Q i a (Twin.view w) v = true := by
  simp only [Bank.Run.test,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Tags.test,Bool.and_eq_true,decide_eq_true_eq]
  rcases h.1 with ten | small
  · refine ⟨Or.inl ten,?_⟩
    have low := h.2
    simp only [Bank.Run.charge,if_pos ten] at low
    simp only [jump,if_pos ten]
    exact low
  have hi := (Twin.raw_guard P hu hb n C X i a w).finish small
  have lo := (raw_under cov (Twin.prices P) (u:=u) (n:=n) hb i a (Twin.view w)).finish
    (lt_of_le_of_lt hi small)
  have le := lo.trans hi
  refine ⟨Or.inr (lt_of_le_of_lt le small),?_⟩
  exact (charge_le (b:=b) (n:=n) (I.fine i a w) (Packed.scale u b n 1) le).trans h.2

theorem pool_ok (hb : b ≠ 0) (cov : Covered C Q (Twin.page X)) (i : Bool) (k v : ℕ)
    (h : Bank.Run.testPool P u b n C I X i k v = true) :
    poolTest (Twin.prices P) u b n C (Twin.page I) Q i k v = true := by
  simp only [Bank.Run.testPool,Bool.and_eq_true,decide_eq_true_eq,Twin.tail_read _ _ _ _ hb] at h
  simp only [poolTest,Bool.and_eq_true,decide_eq_true_eq]
  rcases h.1 with ten | small
  · refine ⟨⟨hb,Or.inl ten⟩,?_⟩
    have low := h.2
    simp only [Bank.Run.charge,if_pos ten] at low
    simp only [Numeric.Lookup.step,if_pos ten]
    exact low
  have le := (pool_under cov P.pool u b n i k 0 (Or.inl hb)).finish small
  refine ⟨⟨hb,Or.inr (lt_of_le_of_lt le small)⟩,?_⟩
  exact (charge_le (b:=b) (n:=n) (I.pool i k) (Packed.scale u b n 1) le).trans h.2

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
