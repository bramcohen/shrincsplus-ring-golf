import LateDirectChain

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Tape
open Finset Numeric Numeric.Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def initial (T : Tape) (R : Numeric.Lookup.Rates) (u n : ℕ) :=
  Numeric.Lookup.step R u 0 n (T.bill 0) (T.full n 1)

def test (T : Tape) (R : Numeric.Lookup.Rates) (u n N : ℕ) :=
  Bank.every (fun k => decide (fineRaw R u 0 n (T.full n 1) false 3 (origin k) < T.marker)) (n+1)
    && decide (Numeric.total (fun k => n.choose k * (u-1)^(n-k) *
        (T.initial R u n).fine false 3 (origin k)) (n+1) ≤ N)

variable {R : Numeric.Lookup.Rates} {u n N : ℕ} {I : ℕ → Page} {T : Tape}

theorem opening_le (val : Numeric.Lookup.Valid R) (hu : Width u) (hn : n ≤ 28)
    (h : T.Sound R u n I) (upper : PageBelow n (I 0) (T.bill 0))
    (tests : T.test R u n N = true) :
    result u n (sharedDeck Direct.deck u) I ≤ N := by
  have ok (b : ℕ) (_ : b ≤ 10) :
      Agrees (sharedDeck Direct.deck u b) 28 (sharedWidth u b) b := Direct.agrees _ _
  have c := (views val hu hn h 10 le_rfl).full
  change Covered T.marker (pad n (truePage u n I 1)) (T.full n 1) at c
  have l := advance_mono_page hu hn (Direct.agrees u 0) (I 0) (pad_le n (truePage u n I 1))
  have p := increase upper (Direct.deck u 0) u 0 (pad n (truePage u n I 1))
  have r := Numeric.Lookup.step_ok (b:=0) val hu hn (T.bill 0) (pad n (truePage u n I 1))
  simp only [Tape.test, Bool.and_eq_true, decide_eq_true_eq, Numeric.total_eq] at tests
  refine (result_le_shared hu hn ok (shared u n I)).trans (le_trans ?_ tests.2)
  apply sum_le_sum
  intro k hk
  apply Nat.mul_le_mul_left
  have size : (origin k).k+(origin k).x+(origin k).y+(origin k).z ≤ n := by
    simpa [origin] using Nat.le_of_lt_succ (mem_range.mp hk)
  rw [exact_step u n I 0 (by decide)]
  refine (l.fine false 3 _ size).trans ((p.fine false 3 _ size).trans
    ((r.fine false 3 _ size).trans ?_))
  have small := of_decide_eq_true (Bank.every_ok tests.1 k (mem_range.mp hk))
  simp only [fineRaw,Reuse.arg_eq] at small
  simp only [initial,Numeric.Lookup.step,Reuse.arg_eq]
  exact charge_le _ _ (((detail_under c R.fine u 0 n false 3 (origin k)).add
    (pool_under c R.pool u 0 n false (origin k).k (cut 0 n (origin k).k) (Or.inr (by simp [cut])))).finish small)

theorem caps (val : Numeric.Lookup.Valid R) {B : Fin 3 → Fin 28 → ℕ} {J : ℕ → ℕ → Page}
    (cert : ∀ k (i : Fin 28), 7 ≤ i.val+1 → ∃ T : Tape,
      T.Sound R (Event.width k) (i.val+1) (J (i.val+1)) ∧
      PageBelow (i.val+1) (J (i.val+1) 0) (T.bill 0) ∧
      T.test R (Event.width k) (i.val+1) (B k i) = true) :
    SharedCaps B Direct.deck J := by
  intro k i hi
  obtain ⟨t,h,u,ok⟩ := cert k i hi
  exact ⟨shared_agrees (fun b _ => Direct.agrees _ _),
    opening_le val (widthOK k) i.isLt h u ok⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Tape
