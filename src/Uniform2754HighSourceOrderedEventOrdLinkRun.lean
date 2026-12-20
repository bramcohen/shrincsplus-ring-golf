import Uniform2754HighSourceOrderedEventOrdLinkAccumulate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (n : ℕ) (R : Fin 11 → Rule) (V : ℕ → ℕ → ℚ)

/-- For every four-day block b in [s,d), verify

* the overflow capacity is at least n,
* every missing-day fee is in [0,1],
* V(b+1) is nonnegative and nondecreasing on counts 0 through 16,
* for c from 0 through min(16,n), the grouped codebook price with
  continuation V(b+1) is at most V(b,c).

The price includes the front correction for counts below 16. At 16
it uses the full companion capacity with no front exclusion. -/
def rowChecks (s d : ℕ) : Prop :=
  ∀ b : Fin 11, s ≤ b.val → b.val < d → PriceOK k b n (R b) (V b.val) (V (b.val+1))

theorem accumulated_nn (s d : ℕ) (h : rowChecks k n R V s d) (z : Population n) :
    0 ≤ accumulated k R s d z := by
  apply prod_nonneg
  intro b hb
  obtain ⟨hs,hd⟩ := (mem_filter.mp hb).2
  exact immediate_nn _ (fun i => ((h b hs hd).valid.fees i).1) _

/-- Telescope the block inequalities. The only hypotheses on the
prices are the finite numerical tests in rowChecks. -/
theorem run_blocks (s d : ℕ) (hs : s ≤ d) (hd : d ≤ 11) (h : rowChecks k n R V s d) :
    avg (fun z : Population n => accumulated k R s d z * V d (clipped k (4*d) z)) ≤
      avg (fun z : Population n => V s (clipped k (4*s) z)) := by
  induction d with
  | zero =>
    have hz : s = 0 := by omega
    subst s
    simp only [accumulated_start,one_mul,le_refl]
  | succ d ih =>
    by_cases he : s = d+1
    · subst s
      simp only [accumulated_start,one_mul,le_refl]
    let b : Fin 11 := ⟨d,hd⟩
    have hb : s ≤ b.val := by change s ≤ d; omega
    have h' : rowChecks k n R V s d := fun i hi hi' => h i hi (by omega)
    apply le_trans _ (ih (by omega) (by omega) h')
    have hp := checked_step k b (accumulated k (n := n) R s d) (R b) (V d) (V (d+1))
      (accumulated_known k R s b) (accumulated_nn k n R V s d h') (h b hb (Nat.lt_succ_self d))
    have hu : ∀ z : Population n, accumulated k R s (d+1) z =
        accumulated k R s d z * charge k b z (R b) := accumulated_next k R s b hb
    simp only [hu,mul_assoc]
    exact hp

#print axioms run_blocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
